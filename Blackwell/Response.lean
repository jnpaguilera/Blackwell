import Blackwell.Mixture

/-!
# The response of the Forecaster

Let `σ` be a behavioral strategy of `J` in the original game with inner winning weight above `15/16`
against every opponent. It is shown that against each strategy `β` of the Challenger the Forecaster
can achieve inner winning weight at least `5/7` in the forecasting game (`exists_forecaster`).

*The response.* At the start of a stage, for each code `k` let `r(k)` be the probability that the
Challenger then supplies the bit `0` if the Forecaster writes `1ᵏ0^(L-k)`. The Forecaster uses the
mixture of two neighboring codes from `Blackwell.Mixture`. Neighboring codes differ in one round, so
the mixture is realized by randomizing in this round only.

*Comparison with the original game.* Let `D(s)` be the mean of `1 / K` over all histories in which
the bits `s` have been supplied and `K < 2`. Then `D(s ⌢ a) ≤ (1 - ηₙ)⁻¹ σ(s)(a) D(s)` at turns of
`J`, and `D(s ⌢ 0) + D(s ⌢ 1) ≤ D(s)` at the other turns. So the quotients `D(s ⌢ a) / D(s)` define
one opponent `ρ` of `J` in the original game, and `D(s)` is at most `8/7` times the weight of `s`
under `(σ, ρ)`.

*The weight of the losing plays.* A certificate for `J`'s winning set against `ρ` gives a tree of
sequences. The Forecaster can lose only on plays for which `K < 2` at the first departure from this
tree, and the total weight of these departures is bounded by the comparison.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {α : Type*} [ICode V α]

/-! ### Means over the coding rounds of one stage -/

namespace StageGame

variable {S : Type*} [ICode V S] [Inhabited S] {G : StageGame V S}
variable {κ : IFun V (Str V (Bool × Bool) × (Bool × Bool)) R}

/-- A history without rounds in the current stage is the start of the stage. -/
lemma start_eq {h : Str V (Bool × Bool)} (hh : G.rnd h = 0) : G.start h = h := by
  induction h using Str.ind with
  | hP => internal
  | nil => simp
  | snoc h x _ =>
    by_cases hc : G.Coding h
    · rw [rnd_coding hc] at hh; exact absurd hh (N.add_one_ne_zero' _)
    · exact start_select hc x

/-- Two functions can be compared after the coding rounds of a stage: there the start, the selected
bits and the state are still those of the beginning `h₀` of the stage, and any given property `Q`
holds that is true at the beginning and preserved in the coding rounds. -/
lemma Ex_stage_mono (hκ : IsKer κ) {h₀ : Str V (Bool × Bool)} (h₁ : G.rnd h₀ = 0)
    (Q : IFun V (Str V (Bool × Bool)) Prop) (hQ₀ : Q h₀)
    (hQ : ∀ h x, G.Coding h → κ (h, x) ≠ 0 → Q h → Q (h ⌢ x))
    {g g' : IFun V (Str V (Bool × Bool)) R}
    (hg : ∀ h, G.start h = h₀ → G.sel h = G.sel h₀ → G.st h = G.st h₀ → ¬ G.Coding h →
      G.rnd h = G.L (G.sel h₀).len → Q h → g h ≤ g' h) :
    Ex κ g (G.L (G.sel h₀).len) h₀ ≤ Ex κ g' (G.L (G.sel h₀).len) h₀ := by
  have hl₀ : h₀.len = G.tm (G.sel h₀).len := by have := (G.time h₀).1; rwa [h₁, add_zero] at this
  let I : IFun V (Str V (Bool × Bool)) Prop := ⟨fun h => h.len ≤ h₀.len + G.L (G.sel h₀).len →
    G.start h = h₀ ∧ G.sel h = G.sel h₀ ∧ G.st h = G.st h₀ ∧ Q h, by internal⟩
  refine Ex_mono_of hκ I (fun h x hI hx hl => ?_) (fun _ => ⟨start_eq h₁, rfl, rfl, hQ₀⟩)
    fun h hI hl => ?_
  · rw [Str.len_snoc] at hl
    have hl' : h.len < h₀.len + G.L (G.sel h₀).len := N.lt_iff_add_one_le.2 hl
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hI hl'.le
    have hc : G.Coding h := by
      have := (G.time h).1
      rw [a₂] at this
      rw [this, hl₀] at hl'
      unfold Coding; rw [a₂]; exact lt_of_add_lt_add_left hl'
    exact ⟨(start_coding hc x).trans a₁, (sel_coding hc x).trans a₂, (st_coding hc x).trans a₃,
      hQ h x hc hx a₄⟩
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := hI hl.le
    rw [hl₀] at hl
    obtain ⟨-, a₅⟩ := time_unique hl le_rfl
    refine hg h a₁ a₂ a₃ (not_coding_of_len hl) a₅ a₄

/-- The same without information about the code. -/
lemma Ex_stage_mono' (hκ : IsKer κ) {h₀ : Str V (Bool × Bool)} (h₁ : G.rnd h₀ = 0)
    {g g' : IFun V (Str V (Bool × Bool)) R}
    (hg : ∀ h, G.start h = h₀ → G.sel h = G.sel h₀ → G.st h = G.st h₀ → ¬ G.Coding h →
      g h ≤ g' h) :
    Ex κ g (G.L (G.sel h₀).len) h₀ ≤ Ex κ g' (G.L (G.sel h₀).len) h₀ :=
  Ex_stage_mono hκ h₁ (⟨fun _ => True, by internal⟩ : IFun V (Str V (Bool × Bool)) Prop) trivial
    (fun _ _ _ _ _ => trivial) fun h a₁ a₂ a₃ a₄ _ _ => hg h a₁ a₂ a₃ a₄

end StageGame

/-! ### The strategy -/

variable (G : StageGame V R) (β : IFun V (Str V (Bool × Bool) × Bool) R)

open Classical in
/-- The strategy that writes the code `k` in every stage: ones in the first `k` rounds. -/
noncomputable def codeStrat (k : N V) : IFun V (Str V (Bool × Bool)) Bool :=
  ⟨fun h => if G.rnd h < k then true else false, by internal⟩

/-- Play of the code `k` against `β`. -/
noncomputable def codeKer (k : N V) : IFun V (Str V (Bool × Bool) × (Bool × Bool)) R :=
  pairKer (pureB R (codeStrat G k)) β

lemma Internal.codeKer {f : α → N V} (hf : Internal V f) :
    Internal V fun x => codeKer G β (f x) := by
  classical
  unfold Blackwell.codeKer pairKer pureB codeStrat; internal

attribute [internal] Internal.codeKer

/-- The probability that `β` selects the bit `0` in the stage that begins with `h`, as a function of
the code of the Forecaster. -/
noncomputable def respProb (h : Str V (Bool × Bool)) : IFun V (N V) R :=
  ⟨fun k => Ex (codeKer G β k) ⟨fun h' => β (h', false), by internal⟩ (G.L (G.sel h).len) h,
    by internal⟩

lemma Internal.respProb {f : α → Str V (Bool × Bool)} (hf : Internal V f) :
    Internal V fun x => respProb G β (f x) := by unfold Blackwell.respProb; internal

attribute [internal] Internal.respProb

/-- The smaller of the two codes used in the stage of `h`. -/
noncomputable def stageCode (h : Str V (Bool × Bool)) : N V :=
  mixCode (prec R (G.sel h).len) (G.L (G.sel h).len) (respProb G β (G.start h))

/-- The probability of the smaller code in the stage of `h`. -/
noncomputable def stageProb (h : Str V (Bool × Bool)) : R :=
  mixProb (prec R (G.sel h).len) (G.L (G.sel h).len) (respProb G β (G.start h))

lemma Internal.stageCode {f : α → Str V (Bool × Bool)} (hf : Internal V f) :
    Internal V fun x => stageCode G β (f x) := by unfold Blackwell.stageCode; internal

lemma Internal.stageProb {f : α → Str V (Bool × Bool)} (hf : Internal V f) :
    Internal V fun x => stageProb G β (f x) := by unfold Blackwell.stageProb; internal

attribute [internal] Internal.stageCode Internal.stageProb

open Classical in
/-- The probability with which the Forecaster writes `1` after `h`. -/
noncomputable def oneProb (h : Str V (Bool × Bool)) : R :=
  if G.rnd h < stageCode G β h then 1
  else if G.rnd h = stageCode G β h then 1 - stageProb G β h else 0

/-- The response of the Forecaster to `β`. -/
noncomputable def forecaster : IFun V (Str V (Bool × Bool) × Bool) R :=
  ⟨fun p => cond p.2 (oneProb G β p.1) (1 - oneProb G β p.1), by
    classical
    unfold oneProb; internal⟩

variable {G β}

lemma respProb_mem (hβ : IsBeh β) (h : Str V (Bool × Bool)) (k : N V) :
    0 ≤ respProb G β h k ∧ respProb G β h k ≤ 1 := by
  have hκ : IsKer (codeKer G β k) := pairKer_isKer (pureB_isBeh _) hβ
  refine ⟨Ex_nonneg hκ (fun h' => hβ.nonneg _ _) _ _, ?_⟩
  have := Ex_mono (g := ⟨fun h' => β (h', false), by internal⟩) (g' := ⟨fun _ => 1, .const _⟩) hκ
    (fun h' => hβ.le_one _ _) (G.L (G.sel h).len) h
  rwa [Ex_const (g := ⟨fun _ => (1 : R), .const _⟩) hκ (fun _ => rfl)] at this

variable (hL : ∀ n, 1 ≤ ncast R (G.L n) * prec R n ^ 2)
include hL

lemma stage_spec (hβ : IsBeh β) (h : Str V (Bool × Bool)) :
    (0 ≤ stageProb G β h ∧ stageProb G β h ≤ 1) ∧ stageCode G β h ≤ G.L (G.sel h).len ∧
      (stageProb G β h = 1 ∨ stageCode G β h + 1 ≤ G.L (G.sel h).len) ∧
      stageProb G β h * (respProb G β (G.start h) (stageCode G β h) /
          fore (prec R (G.sel h).len) (stageCode G β h) false) +
        (1 - stageProb G β h) * (respProb G β (G.start h) (stageCode G β h + 1) /
          fore (prec R (G.sel h).len) (stageCode G β h + 1) false) ≤
          (1 - prec R (G.sel h).len)⁻¹ ∧
      stageProb G β h * ((1 - respProb G β (G.start h) (stageCode G β h)) /
          fore (prec R (G.sel h).len) (stageCode G β h) true) +
        (1 - stageProb G β h) * ((1 - respProb G β (G.start h) (stageCode G β h + 1)) /
          fore (prec R (G.sel h).len) (stageCode G β h + 1) true) ≤
          (1 - prec R (G.sel h).len)⁻¹ :=
  mix_spec (prec_pos (G.sel h).len) (prec_le_half (R := R) (G.sel h).len) (hL _)
    (respProb_mem (G := G) hβ (G.start h))

lemma forecaster_isBeh (hβ : IsBeh β) : IsBeh (forecaster G β) where
  nonneg h a := by
    have h₁ := (stage_spec hL hβ h).1
    change 0 ≤ cond a (oneProb G β h) (1 - oneProb G β h)
    have h₂ : 0 ≤ oneProb G β h ∧ oneProb G β h ≤ 1 := by
      unfold oneProb
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨sub_nonneg.2 h₁.2, sub_le_self _ h₁.1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    cases a
    · exact sub_nonneg.2 h₂.2
    · exact h₂.1
  sum_one h := by simp [forecaster]

omit hL in
lemma codeKer_apply (k : N V) (h : Str V (Bool × Bool)) (x : Bool × Bool)
    [Decidable (G.rnd h < k)] :
    codeKer G β k (h, x) =
      (if x.1 = (if G.rnd h < k then true else false) then 1 else 0) * β (h, x.2) := by
  rw [codeKer, pairKer_apply, pureB_apply]
  congr 3
  simp only [codeStrat, IFun.coe_mk]
  congr

omit hL in
/-- **The mixture.** From any history in a stage on, the means under the response are the mixtures
of the means under the two codes. -/
lemma Ex_forecaster (g : IFun V (Str V (Bool × Bool)) R) (k : N V) :
    ∀ h, G.rnd h + k = G.L (G.sel h).len →
      (G.rnd h ≤ stageCode G β h → Ex (pairKer (forecaster G β) β) g k h =
        stageProb G β h * Ex (codeKer G β (stageCode G β h)) g k h +
          (1 - stageProb G β h) * Ex (codeKer G β (stageCode G β h + 1)) g k h) ∧
      (stageCode G β h < G.rnd h → Ex (pairKer (forecaster G β) β) g k h =
          Ex (codeKer G β (stageCode G β h)) g k h ∧
        Ex (pairKer (forecaster G β) β) g k h =
          Ex (codeKer G β (stageCode G β h + 1)) g k h) := by
  classical
  induction k using N.ind with
  | hP => internal
  | zero =>
    intro h _
    simp only [Ex_zero, and_self, implies_true, and_true]
    intro _; ring
  | succ k ih =>
    intro h hh
    have hc : G.Coding h := by
      unfold StageGame.Coding; rw [← hh]
      exact lt_of_lt_of_le (N.lt_add_one' _) (add_le_add_right (le_add_self) _)
    have e₁ : ∀ x, stageCode G β (h ⌢ x) = stageCode G β h := fun x => by
      unfold stageCode; rw [StageGame.sel_coding hc, StageGame.start_coding hc]
    have e₂ : ∀ x, stageProb G β (h ⌢ x) = stageProb G β h := fun x => by
      unfold stageProb; rw [StageGame.sel_coding hc, StageGame.start_coding hc]
    have ih' := fun x => ih (h ⌢ x) (by
      rw [StageGame.rnd_coding hc, StageGame.sel_coding hc, add_assoc, add_comm 1 k, hh])
    simp only [e₁, e₂, StageGame.rnd_coding hc] at ih'
    generalize hj : stageCode G β h = j at *
    generalize hθ : stageProb G β h = θ at *
    have hp : ∀ a, forecaster G β (h, a) = cond a (oneProb G β h) (1 - oneProb G β h) :=
      fun _ => rfl
    simp only [Ex_succ, Fintype.sum_prod_type, Fintype.sum_bool, codeKer_apply, pairKer_apply, hp]
    refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩
    · rcases h₁.lt_or_eq with h₂ | h₂
      · -- both codes have a `1` in this round
        have h₃ : oneProb G β h = 1 := by unfold oneProb; rw [hj, ite_eq_left h₂]
        have h₄ : G.rnd h < j + 1 := h₂.trans (N.lt_add_one' j)
        have h₅ := fun x => (ih' x).1 (N.lt_iff_add_one_le.1 h₂)
        simp only [h₃, h₂, h₄, h₅, ite_true, cond]
        simp only [reduceCtorEq, ite_false]
        ring
      · -- the codes differ in this round
        have h₃ : oneProb G β h = 1 - θ := by
          unfold oneProb; rw [hj, hθ, ite_eq_right (h₂ ▸ lt_irrefl _), ite_eq_left h₂]
        have h₄ : G.rnd h < j + 1 := h₂ ▸ N.lt_add_one' _
        have h₅ : ¬ G.rnd h < j := h₂ ▸ lt_irrefl _
        have h₆ := fun x => (ih' x).2 (h₂ ▸ N.lt_add_one' _)
        simp only [h₃, h₄, h₅, ite_true, ite_false, cond]
        simp only [reduceCtorEq, ite_false]
        rw [← (h₆ (true, true)).2, ← (h₆ (true, false)).2, ← (h₆ (false, true)).1,
          ← (h₆ (false, false)).1]
        ring
    · -- both codes have a `0` in this round
      have h₃ : oneProb G β h = 0 := by
        unfold oneProb; rw [hj, ite_eq_right h₁.not_gt, ite_eq_right h₁.ne']
      have h₄ : ¬ G.rnd h < j := h₁.not_gt
      have h₅ : ¬ G.rnd h < j + 1 := not_lt.2 (N.lt_iff_add_one_le.1 h₁)
      have h₆ := fun x => (ih' x).2 (h₁.trans (N.lt_add_one' _))
      simp only [h₃, h₄, h₅, ite_false, cond]
      simp only [reduceCtorEq, ite_true, ite_false]
      rw [← (h₆ (false, true)).1, ← (h₆ (false, false)).1, ← (h₆ (false, true)).2,
        ← (h₆ (false, false)).2]
      constructor <;> ring

/-- The bit `a` weighted by the reciprocal of its forecast probability, in the selection round. -/
noncomputable def ratio (G : StageGame V R) (β : IFun V (Str V (Bool × Bool) × Bool) R) (a : Bool) :
    IFun V (Str V (Bool × Bool)) R :=
  ⟨fun h => β (h, a) / fore (prec R (G.sel h).len) (G.cod h) a, by internal⟩

omit hL in
/-- The mean of `ratio` if the Forecaster writes the code `k`. -/
lemma Ex_ratio_code (hβ : IsBeh β) {h₀ : Str V (Bool × Bool)} (h₁ : G.rnd h₀ = 0) {k : N V}
    (hk : k ≤ G.L (G.sel h₀).len) (a : Bool) :
    Ex (codeKer G β k) (ratio G β a) (G.L (G.sel h₀).len) h₀ =
      cond a (1 - respProb G β h₀ k) (respProb G β h₀ k) /
        fore (prec R (G.sel h₀).len) k a := by
  classical
  have hκ : IsKer (codeKer G β k) := pairKer_isKer (pureB_isBeh _) hβ
  have hc₀ : G.cod h₀ = 0 := le_antisymm (h₁ ▸ StageGame.cod_le h₀) zero_le
  let g : IFun V (Str V (Bool × Bool)) R :=
    ⟨fun h => (fore (prec R (G.sel h₀).len) k a)⁻¹ * β (h, a), by internal⟩
  -- after the coding rounds the code is `k`
  have hQ : ∀ h x, G.Coding h → codeKer G β k (h, x) ≠ 0 →
      G.cod h = min (G.rnd h) k → G.cod (h ⌢ x) = min (G.rnd (h ⌢ x)) k := fun h x hc hx hq => by
    have hx' : x.1 = if G.rnd h < k then true else false := by
      by_contra hn; exact hx (by rw [codeKer_apply, ite_eq_right hn, zero_mul])
    rw [StageGame.cod_coding hc, StageGame.rnd_coding hc, hq, hx']
    by_cases h' : G.rnd h < k
    · rw [min_eq_left h'.le, min_eq_left (N.lt_iff_add_one_le.1 h')]; simp [h']
    · have h'' := not_lt.1 h'
      rw [min_eq_right h'', min_eq_right (h''.trans (N.lt_add_one' _).le)]; simp [h']
  have hval : ∀ h, G.sel h = G.sel h₀ → G.rnd h = G.L (G.sel h₀).len →
      G.cod h = min (G.rnd h) k → ratio G β a h = g h := fun h a₂ a₅ a₆ => by
    have : G.cod h = k := by rw [a₆, a₅, min_eq_right hk]
    simp only [ratio, g, IFun.coe_mk, a₂, this, div_eq_inv_mul]
  let Q : IFun V (Str V (Bool × Bool)) Prop := ⟨fun h => G.cod h = min (G.rnd h) k, by internal⟩
  have hQ₀ : G.cod h₀ = min (G.rnd h₀) k := by rw [hc₀, h₁, min_eq_left zero_le]
  have h₂ : Ex (codeKer G β k) (ratio G β a) (G.L (G.sel h₀).len) h₀ =
      Ex (codeKer G β k) g (G.L (G.sel h₀).len) h₀ :=
    le_antisymm
      (StageGame.Ex_stage_mono hκ h₁ Q hQ₀ hQ fun h _ a₂ _ _ a₅ a₆ => (hval h a₂ a₅ a₆).le)
      (StageGame.Ex_stage_mono hκ h₁ Q hQ₀ hQ fun h _ a₂ _ _ a₅ a₆ => (hval h a₂ a₅ a₆).ge)
  rw [h₂, Ex_mul (G := g) (g := ⟨fun h => β (h, a), by internal⟩) _ (fun _ => rfl), div_eq_inv_mul]
  congr 1
  cases a with
  | false => rfl
  | true =>
    rw [Ex_sub (G := ⟨fun h => β (h, true), by internal⟩) (g := ⟨fun _ => 1, .const _⟩)
      (g' := ⟨fun h => β (h, false), by internal⟩)
      (fun h => by simp only [IFun.coe_mk]; linarith [hβ.sum_one h]),
      Ex_const (g := ⟨fun _ => (1 : R), .const _⟩) hκ (fun _ => rfl)]
    rfl

/-- **The response in one stage.** For both bits `a`, the mean of the probability of `a` divided by
its forecast probability is at most `(1 - ηₙ)⁻¹`. -/
theorem Ex_ratio_le (hβ : IsBeh β) {h₀ : Str V (Bool × Bool)} (h₁ : G.rnd h₀ = 0) (a : Bool) :
    Ex (pairKer (forecaster G β) β) (ratio G β a) (G.L (G.sel h₀).len) h₀ ≤
      (1 - prec R (G.sel h₀).len)⁻¹ := by
  obtain ⟨-, h₃, h₄, h₅, h₆⟩ := stage_spec hL hβ h₀
  have hs := StageGame.start_eq h₁
  rw [(Ex_forecaster (ratio G β a) (G.L (G.sel h₀).len) h₀ (by rw [h₁, zero_add])).1
    (h₁ ▸ zero_le)]
  rw [Ex_ratio_code hβ h₁ h₃]
  have h₇ : (1 - stageProb G β h₀) * Ex (codeKer G β (stageCode G β h₀ + 1)) (ratio G β a)
      (G.L (G.sel h₀).len) h₀ = (1 - stageProb G β h₀) *
        (cond a (1 - respProb G β h₀ (stageCode G β h₀ + 1))
          (respProb G β h₀ (stageCode G β h₀ + 1)) /
          fore (prec R (G.sel h₀).len) (stageCode G β h₀ + 1) a) := by
    rcases h₄ with h₄ | h₄
    · rw [h₄, sub_self, zero_mul, zero_mul]
    · rw [Ex_ratio_code hβ h₁ h₄]
  rw [h₇]
  rw [hs] at h₅ h₆
  cases a
  · exact h₅
  · exact h₆

end Blackwell
