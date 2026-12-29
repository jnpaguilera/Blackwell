import Blackwell.Response

/-!
# Comparison of the forecasting game with the original game

This file completes the argument described in `Blackwell.Response`: the comparison of weights with
the original game (`selected_le`), and the bound `5/7` for the inner winning weight of the
Forecaster's response (`exists_forecaster`).
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {α : Type*} [ICode V α]

/-! ### Weights of finite sequences -/

/-- The product of the transition probabilities along a finite sequence. -/
noncomputable def wt {X : Type*} [ICode V X] (κ : IFun V (Str V X × X) R) (s : Str V X) : R :=
  srec 1 ⟨fun p => p.2 * κ p.1, by internal⟩ s

lemma Internal.wt {X : Type*} [ICode V X] {κ : IFun V (Str V X × X) R} {f : α → Str V X}
    (hf : Internal V f) : Internal V fun x => wt κ (f x) := by unfold Blackwell.wt; internal

attribute [internal] Internal.wt

@[simp] lemma wt_nil {X : Type*} [ICode V X] (κ : IFun V (Str V X × X) R) : wt κ Str.nil = 1 :=
  srec_nil

lemma wt_snoc {X : Type*} [ICode V X] (κ : IFun V (Str V X × X) R) (s : Str V X) (x : X) :
    wt κ (s ⌢ x) = wt κ s * κ (s, x) := srec_snoc s x

/-! ### Means over one stage -/

lemma sum_pairKer {φ β : IFun V (Str V (Bool × Bool) × Bool) R} (hφ : IsBeh φ)
    (h : Str V (Bool × Bool)) (a : Bool) (X : R) :
    ∑ x, pairKer φ β (h, x) * (if x.2 = a then X else 0) = β (h, a) * X := by
  simp only [pairKer_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have := hφ.sum_one h
  cases a <;> simp <;> linear_combination (β (h, _) * X) * this

namespace StageGame

variable {S : Type*} [ICode V S] [Inhabited S] {G : StageGame V S}
variable {κ : IFun V (Str V (Bool × Bool) × (Bool × Bool)) R}

lemma Ex_tm_succ (g : IFun V (Str V (Bool × Bool)) R) (n : N V) :
    Ex κ g (G.tm (n + 1)) = Ex κ (Ex κ (Ex κ g 1) (G.L n)) (G.tm n) := by
  rw [← Ex_add, ← Ex_add, tm_succ, add_assoc]

/-- An upper bound for the mean after `n + 1` stages from upper bounds for stage `n`. -/
lemma Ex_stage_le (hκ : IsKer κ) {g g' : IFun V (Str V (Bool × Bool)) R} {n : N V}
    (h : ∀ h₀, G.rnd h₀ = 0 → (G.sel h₀).len = n →
      Ex κ (Ex κ g 1) (G.L (G.sel h₀).len) h₀ ≤ g' h₀) :
    Ex κ g (G.tm (n + 1)) Str.nil ≤ Ex κ g' (G.tm n) Str.nil := by
  rw [Ex_tm_succ]
  refine Ex_mono_of hκ ⟨fun _ => True, by internal⟩ (fun _ _ _ _ => trivial) trivial
    fun h₀ _ hl => ?_
  rw [Str.len_nil, zero_add] at hl
  obtain ⟨h₁, h₂⟩ := len_sel_tm hl
  have := h h₀ h₂ h₁
  rwa [h₁] at this

/-- A lower bound for the mean after `n + 1` stages from lower bounds for stage `n`. -/
lemma le_Ex_stage (hκ : IsKer κ) {g g' : IFun V (Str V (Bool × Bool)) R} {n : N V}
    (h : ∀ h₀, G.rnd h₀ = 0 → (G.sel h₀).len = n →
      g' h₀ ≤ Ex κ (Ex κ g 1) (G.L (G.sel h₀).len) h₀) :
    Ex κ g' (G.tm n) Str.nil ≤ Ex κ g (G.tm (n + 1)) Str.nil := by
  rw [Ex_tm_succ]
  refine Ex_mono_of hκ ⟨fun _ => True, by internal⟩ (fun _ _ _ _ => trivial) trivial
    fun h₀ _ hl => ?_
  rw [Str.len_nil, zero_add] at hl
  obtain ⟨h₁, h₂⟩ := len_sel_tm hl
  have := h h₀ h₂ h₁
  rwa [h₁] at this

open Classical in
/-- Summation over the selected bits. If the weight of the histories with `m` selected bits `s`,
multiplied by `X`, is at most `C` times the weight of `s` under `κ'`, then a corresponding
inequality holds for the means of every function of the selected bits. -/
lemma Ex_selected_le (hκ : IsKer κ) {κ' : IFun V (Str V Bool × Bool) R} {m M : N V} {C : R}
    {X : IFun V (Str V (Bool × Bool)) R} {b : IFun V (Str V Bool) R} (hX : ∀ h, 0 ≤ X h)
    (hb : ∀ s, 0 ≤ b s) (hm : ∀ h : Str V (Bool × Bool), h.len = M → (G.sel h).len = m)
    (hs : ∀ s, s.len = m → Ex κ ⟨fun h => if G.sel h = s then X h else 0, by internal⟩ M Str.nil ≤
      C * wt κ' s) :
    Ex κ ⟨fun h => X h * b (G.sel h), by internal⟩ M Str.nil ≤ C * Ex κ' b m Str.nil := by
  have key : ∀ k : N V, ∀ t, t.len + k = m →
      Ex κ ⟨fun h => if Pre t (pad (G.sel h)) then X h * b (G.sel h) else 0, by internal⟩ M
        Str.nil ≤ C * (wt κ' t * Ex κ' b k t) := by
    intro k
    induction k using N.ind with
    | hP => internal
    | zero =>
      intro t ht
      rw [add_zero] at ht
      have h₁ := mul_le_mul_of_nonneg_left (hs t ht) (hb t)
      rw [← Ex_mul (G := ⟨fun h => b t * (if G.sel h = t then X h else 0), by internal⟩) _
        (fun _ => rfl)] at h₁
      rw [Ex_zero]
      refine (Ex_mono_of hκ ⟨fun _ => True, by internal⟩ (fun _ _ _ _ => trivial) trivial
        fun h _ hl => ?_).trans (h₁.trans (by linarith))
      rw [Str.len_nil, zero_add] at hl
      simp only [IFun.coe_mk]
      by_cases h' : Pre t (pad (G.sel h))
      · have h₂ : G.sel h = t := by
          unfold Pre at h'
          rw [ht, ← hm h hl, res_pad] at h'; exact h'
        rw [ite_eq_left h', ite_eq_left h₂, h₂, mul_comm]
      · rw [ite_eq_right h']
        exact mul_nonneg (hb t) (by split_ifs; exacts [hX h, le_rfl])
    | succ k ih =>
      intro t ht
      have h₁ := ih (t ⌢ false) (by rw [Str.len_snoc, add_assoc, add_comm 1 k, ht])
      have h₂ := ih (t ⌢ true) (by rw [Str.len_snoc, add_assoc, add_comm 1 k, ht])
      rw [Ex_succ, Fintype.sum_bool]
      rw [wt_snoc] at h₁ h₂
      have h₃ := Ex_linear (κ := κ)
        (g := ⟨fun h => if Pre (t ⌢ false) (pad (G.sel h)) then X h * b (G.sel h) else 0,
          by internal⟩)
        (g' := ⟨fun h => if Pre (t ⌢ true) (pad (G.sel h)) then X h * b (G.sel h) else 0,
          by internal⟩)
        (G := ⟨fun h => (if Pre (t ⌢ false) (pad (G.sel h)) then X h * b (G.sel h) else 0) +
          (if Pre (t ⌢ true) (pad (G.sel h)) then X h * b (G.sel h) else 0), by internal⟩)
        1 1 (fun _ => by simp only [IFun.coe_mk]; ring) M Str.nil
      refine (Ex_mono hκ (fun h => ?_) M Str.nil).trans (h₃.le.trans (by linarith))
      simp only [IFun.coe_mk]
      have h₄ := mul_nonneg (hX h) (hb (G.sel h))
      by_cases h' : Pre t (pad (G.sel h))
      · rw [ite_eq_left h']
        have h₅ : Pre (t ⌢ pad (G.sel h) t.len) (pad (G.sel h)) := by
          unfold Pre at h' ⊢
          rw [Str.len_snoc, res_succ, h']
        cases h₆ : pad (G.sel h) t.len with
        | false => rw [h₆] at h₅; rw [ite_eq_left h₅]; split_ifs <;> linarith
        | true => rw [h₆] at h₅; rw [ite_eq_left h₅]; split_ifs <;> linarith
      · rw [ite_eq_right h']; split_ifs <;> linarith
  have := key m Str.nil (by simp)
  rw [wt_nil, one_mul] at this
  refine le_trans (le_of_eq ?_) this
  congr 2
  ext h
  simp [Pre]

end StageGame

/-! ### The comparison -/

variable {J : Bool} {σ : IFun V (Str V Bool × Bool) R} {L : IFun V (N V) (N V)}
variable {β : IFun V (Str V (Bool × Bool) × Bool) R}

variable (J σ L β) in
/-- The transition probabilities of the Forecaster's response against `β`. -/
noncomputable def respKer : IFun V (Str V (Bool × Bool) × (Bool × Bool)) R :=
  pairKer (forecaster (forecastGame J σ L) β) β

open Classical in
variable (J σ L) in
/-- `1 / K` on the histories with selected bits `s` and `K < 2`, and `0` otherwise. -/
noncomputable def invK (s : Str V Bool) : IFun V (Str V (Bool × Bool)) R :=
  ⟨fun h => if (forecastGame J σ L).sel h = s ∧ (forecastGame J σ L).st h < 2 then
    ((forecastGame J σ L).st h)⁻¹ else 0, by internal⟩

variable (J σ L β) in
/-- The number `D(s)`: the mean of `1 / K` over the histories with selected bits `s` and `K < 2`. -/
noncomputable def meanInv (s : Str V Bool) : R :=
  Ex (respKer J σ L β) (invK J σ L s) ((forecastGame J σ L).tm s.len) Str.nil

lemma Internal.invK {f : α → Str V Bool} (hf : Internal V f) :
    Internal V fun x => invK J σ L (f x) := by
  classical
  unfold Blackwell.invK; internal

attribute [internal] Internal.invK

lemma Internal.meanInv {f : α → Str V Bool} (hf : Internal V f) :
    Internal V fun x => meanInv J σ L β (f x) := by unfold Blackwell.meanInv; internal

attribute [internal] Internal.meanInv

section comparison
variable (hL : ∀ n, 1 ≤ ncast R (L n) * prec R n ^ 2) (hσ : IsBeh σ) (hβ : IsBeh β)
include hL hσ hβ

lemma respKer_isKer : IsKer (respKer J σ L β) :=
  pairKer_isKer (forecaster_isBeh (G := forecastGame J σ L) hL hβ) hβ

omit hL hβ in
lemma invK_nonneg (s : Str V Bool) (h : Str V (Bool × Bool)) : 0 ≤ invK J σ L s h := by
  classical
  simp only [invK, IFun.coe_mk]
  split_ifs
  · exact inv_nonneg.2 (st_bound hσ h).1.le
  · exact le_rfl

lemma meanInv_nonneg (s : Str V Bool) : 0 ≤ meanInv J σ L β s :=
  Ex_nonneg (respKer_isKer hL hσ hβ) (invK_nonneg hσ s) _ _

/-- The step at turns of `J`. -/
lemma meanInv_turn {s : Str V Bool} (hs : turn s = J) (a : Bool) : meanInv J σ L β (s ⌢ a) ≤
    (1 - prec R s.len)⁻¹ * σ (s, a) * meanInv J σ L β s := by
  classical
  have hκ := respKer_isKer (J := J) hL hσ hβ
  have hφ := forecaster_isBeh (G := forecastGame J σ L) hL hβ
  unfold meanInv
  rw [Str.len_snoc, ← Ex_mul (G := ⟨fun h => (1 - prec R s.len)⁻¹ * σ (s, a) * invK J σ L s h,
    by internal⟩) _ (fun _ => rfl)]
  refine StageGame.Ex_stage_le hκ fun h₀ h₁ h₂ => ?_
  -- on the histories of this stage, compare with a multiple of `ratio`
  let C : R := σ (s, a) * invK J σ L s h₀
  have hC : 0 ≤ C := mul_nonneg (hσ.nonneg _ _) (invK_nonneg hσ s h₀)
  have h₃ : Ex (respKer J σ L β) (Ex (respKer J σ L β) (invK J σ L (s ⌢ a)) 1)
      ((forecastGame J σ L).L ((forecastGame J σ L).sel h₀).len) h₀ ≤
      Ex (respKer J σ L β) ⟨fun h => C * ratio (forecastGame J σ L) β a h, by internal⟩
        ((forecastGame J σ L).L ((forecastGame J σ L).sel h₀).len) h₀ := by
    refine StageGame.Ex_stage_mono' hκ h₁ fun h _ a₂ a₃ hc => ?_
    rw [Ex_one]
    have hq := fore_pos (prec_pos (R := R) ((forecastGame J σ L).sel h).len)
      (prec_le_half _) ((forecastGame J σ L).cod h) a
    have key : ∀ x : Bool × Bool, invK J σ L (s ⌢ a) (h ⌢ x) ≤ if x.2 = a then
        C / fore (prec R ((forecastGame J σ L).sel h).len) ((forecastGame J σ L).cod h) a
        else 0 := fun x => by
      simp only [invK, IFun.coe_mk, StageGame.sel_select hc, StageGame.st_select hc,
        forecastGame_upd, Str.snoc_inj]
      by_cases h' : ((forecastGame J σ L).sel h = s ∧ x.2 = a) ∧
          updK J σ ((forecastGame J σ L).sel h) ((forecastGame J σ L).cod h) x.2
            ((forecastGame J σ L).st h) < 2
      · rw [ite_eq_left h', ite_eq_left h'.1.2]
        obtain ⟨⟨e₁, e₂⟩, h₅⟩ := h'
        rw [e₁, e₂] at h₅ ⊢
        have hK : (forecastGame J σ L).st h ≠ 2 := fun h₆ => by
          rw [h₆, updK_two] at h₅; exact lt_irrefl _ h₅
        have hσa : σ (s, a) ≠ 0 := fun h₆ => by
          rw [updK_zero hs h₆] at h₅; exact lt_irrefl _ h₅
        have hK₀ := (st_bound (L := L) (J := J) hσ h).1
        have hK₂ : (forecastGame J σ L).st h < 2 := lt_of_le_of_ne (st_bound hσ h).2 hK
        rw [updK_pos hs hσa _ hK] at h₅ ⊢
        rw [min_eq_right ((min_lt_iff.1 h₅).resolve_left (lt_irrefl _)).le]
        have : C = σ (s, a) * ((forecastGame J σ L).st h)⁻¹ := by
          simp only [C, invK, IFun.coe_mk]
          rw [ite_eq_left ⟨a₂ ▸ e₁, a₃ ▸ hK₂⟩, a₃]
        rw [this, inv_div, e₁] at *
        rw [div_mul_eq_div_div, div_eq_mul_inv (σ (s, a))]
      · rw [ite_eq_right h']
        split_ifs
        · exact div_nonneg hC hq.le
        · exact le_rfl
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x)
      (hκ.nonneg _ _)).trans (le_of_eq ?_)
    rw [respKer, sum_pairKer hφ]
    simp only [ratio, IFun.coe_mk]
    ring
  refine h₃.trans ?_
  rw [Ex_mul (g := ratio (forecastGame J σ L) β a) C (fun _ => rfl)]
  have h₄ := mul_le_mul_of_nonneg_left (Ex_ratio_le (G := forecastGame J σ L) hL hβ h₁ a) hC
  rw [h₂] at h₄ ⊢
  refine h₄.trans (le_of_eq ?_)
  simp only [C, IFun.coe_mk]; ring

/-- The step at turns of the other player. -/
lemma meanInv_other {s : Str V Bool} (hs : turn s ≠ J) :
    meanInv J σ L β (s ⌢ false) + meanInv J σ L β (s ⌢ true) ≤ meanInv J σ L β s := by
  classical
  have hκ := respKer_isKer (J := J) hL hσ hβ
  unfold meanInv
  have h₀ := Ex_linear (κ := respKer J σ L β) (g := invK J σ L (s ⌢ false))
    (g' := invK J σ L (s ⌢ true))
    (G := ⟨fun h => invK J σ L (s ⌢ false) h + invK J σ L (s ⌢ true) h, by internal⟩) 1 1
    (fun _ => by simp only [IFun.coe_mk]; ring) ((forecastGame J σ L).tm (s.len + 1)) Str.nil
  rw [one_mul, one_mul] at h₀
  rw [Str.len_snoc, Str.len_snoc, ← h₀]
  refine StageGame.Ex_stage_le hκ fun h₀ h₁ _ => ?_
  have h₃ : ∀ h, (forecastGame J σ L).start h = h₀ →
      (forecastGame J σ L).sel h = (forecastGame J σ L).sel h₀ →
      (forecastGame J σ L).st h = (forecastGame J σ L).st h₀ → ¬ (forecastGame J σ L).Coding h →
      Ex (respKer J σ L β) ⟨fun h => invK J σ L (s ⌢ false) h + invK J σ L (s ⌢ true) h,
        by internal⟩ 1 h ≤ (⟨fun _ => invK J σ L s h₀, .const _⟩ :
          IFun V (Str V (Bool × Bool)) R) h := fun h _ a₂ a₃ hc => by
    rw [Ex_one, IFun.coe_mk, ← one_mul (invK J σ L s h₀), ← hκ.sum_one h, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hκ.nonneg _ _)
    have h₄ := invK_nonneg (J := J) (L := L) hσ s h₀
    simp only [invK, IFun.coe_mk, StageGame.sel_select hc, StageGame.st_select hc,
      forecastGame_upd, Str.snoc_inj] at h₄ ⊢
    by_cases h' : (forecastGame J σ L).sel h = s
    · rw [← a₂, ← a₃] at h₄ ⊢
      rw [h', updK_other hs]
      cases x.2 <;> simp
    · simp only [h', false_and, ite_false, add_zero]; exact h₄
  refine (StageGame.Ex_stage_mono' hκ h₁ h₃).trans (le_of_eq ?_)
  exact Ex_const (g := ⟨fun _ => invK J σ L s h₀, .const _⟩) hκ (fun _ => rfl) _ _

variable (J σ L β) in
omit hL hσ hβ in
/-- The opponent of `J` in the original game that corresponds to the response: the quotient
`D(s ⌢ 0) / D(s)` is the probability of the bit `0`. -/
noncomputable def opponent : IFun V (Str V Bool × Bool) R :=
  ⟨fun p => cond p.2 (1 - min 1 (meanInv J σ L β (p.1 ⌢ false) / meanInv J σ L β p.1))
    (min 1 (meanInv J σ L β (p.1 ⌢ false) / meanInv J σ L β p.1)), by internal⟩

lemma opponent_isBeh : IsBeh (opponent J σ L β) where
  nonneg s a := by
    have h₁ : 0 ≤ min 1 (meanInv J σ L β (s ⌢ false) / meanInv J σ L β s) :=
      le_min zero_le_one (div_nonneg (meanInv_nonneg hL hσ hβ _) (meanInv_nonneg hL hσ hβ _))
    cases a
    · exact h₁
    · exact sub_nonneg.2 (min_le_left _ _)
  sum_one s := by simp [opponent]

lemma meanInv_opponent {s : Str V Bool} (hs : turn s ≠ J) (a : Bool) :
    meanInv J σ L β (s ⌢ a) ≤ opponent J σ L β (s, a) * meanInv J σ L β s := by
  have h₁ := meanInv_other hL hσ hβ hs
  have h₂ := meanInv_nonneg (J := J) hL hσ hβ (s ⌢ false)
  have h₃ := meanInv_nonneg (J := J) hL hσ hβ (s ⌢ true)
  rcases (meanInv_nonneg (J := J) hL hσ hβ s).eq_or_lt with h₄ | h₄
  · rw [← h₄] at h₁ ⊢
    rw [mul_zero]; cases a <;> linarith
  · have h₅ : meanInv J σ L β (s ⌢ false) / meanInv J σ L β s ≤ 1 :=
      (div_le_one h₄).2 (by linarith)
    have h₆ : meanInv J σ L β (s ⌢ false) / meanInv J σ L β s * meanInv J σ L β s =
        meanInv J σ L β (s ⌢ false) := div_mul_cancel₀ _ h₄.ne'
    cases a
    · simp only [opponent, IFun.coe_mk, cond, min_eq_right h₅, h₆, le_refl]
    · simp only [opponent, IFun.coe_mk, cond, min_eq_right h₅, sub_mul, one_mul, h₆]; linarith

/-- **Comparison.** `D(s)` is at most `8/7` times the weight of `s` under `σ` and one opponent. -/
theorem meanInv_le (s : Str V Bool) : meanInv J σ L β s * (7 / 8 + 2 * prec R s.len) ≤
    wt (altKer J σ (opponent J σ L β)) s := by
  classical
  induction s using Str.ind with
  | hP => internal
  | nil =>
    have : meanInv J σ L β Str.nil = 1 := by
      unfold meanInv
      rw [Str.len_nil, StageGame.tm_zero, Ex_zero]
      simp [invK]
    rw [this, Str.len_nil, prec_zero, wt_nil]; norm_num
  | snoc s a ih =>
    have hp := prec_pos (R := R) s.len
    have hp' := prec_le (R := R) s.len
    have h₀ := meanInv_nonneg (J := J) hL hσ hβ s
    rw [wt_snoc, altKer_apply, Str.len_snoc, two_mul_prec]
    by_cases hs : turn s = J
    · rw [ite_eq_left hs]
      have h₁ := meanInv_turn hL hσ hβ hs a
      have h₂ : 0 < 1 - prec R s.len := by linarith
      have h₃ : (1 - prec R s.len)⁻¹ * (7 / 8 + prec R s.len) ≤ 7 / 8 + 2 * prec R s.len := by
        rw [inv_mul_le_iff₀ h₂]; nlinarith
      calc meanInv J σ L β (s ⌢ a) * (7 / 8 + prec R s.len) ≤
          (1 - prec R s.len)⁻¹ * σ (s, a) * meanInv J σ L β s * (7 / 8 + prec R s.len) :=
            mul_le_mul_of_nonneg_right h₁ (by linarith)
        _ = σ (s, a) * meanInv J σ L β s * ((1 - prec R s.len)⁻¹ * (7 / 8 + prec R s.len)) := by
            ring
        _ ≤ σ (s, a) * meanInv J σ L β s * (7 / 8 + 2 * prec R s.len) :=
            mul_le_mul_of_nonneg_left h₃ (mul_nonneg (hσ.nonneg _ _) h₀)
        _ = meanInv J σ L β s * (7 / 8 + 2 * prec R s.len) * σ (s, a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (hσ.nonneg _ _)
    · rw [ite_eq_right hs]
      have h₁ := meanInv_opponent hL hσ hβ hs a
      have hρ := (opponent_isBeh (J := J) hL hσ hβ).nonneg s a
      calc meanInv J σ L β (s ⌢ a) * (7 / 8 + prec R s.len) ≤
          opponent J σ L β (s, a) * meanInv J σ L β s * (7 / 8 + prec R s.len) :=
            mul_le_mul_of_nonneg_right h₁ (by linarith)
        _ ≤ opponent J σ L β (s, a) * meanInv J σ L β s * (7 / 8 + 2 * prec R s.len) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hρ h₀)
        _ = meanInv J σ L β s * (7 / 8 + 2 * prec R s.len) * opponent J σ L β (s, a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hρ

open Classical in
/-- The weight of the histories with selected bits `s` and `K < 2`. -/
theorem selected_le (s : Str V Bool) : Ex (respKer J σ L β)
    ⟨fun h => if (forecastGame J σ L).sel h = s then
      (if (forecastGame J σ L).st h < 2 then 1 else 0) else 0, by internal⟩
    ((forecastGame J σ L).tm s.len) Str.nil ≤
      16 / 7 * wt (altKer J σ (opponent J σ L β)) s := by
  have h₁ := meanInv_le (J := J) hL hσ hβ s
  have h₂ := meanInv_nonneg (J := J) hL hσ hβ s
  have h₃ := mul_nonneg h₂ (prec_pos (R := R) s.len).le
  refine le_trans ?_ (by linarith : 2 * meanInv J σ L β s ≤ _)
  unfold meanInv
  rw [← Ex_mul (G := ⟨fun h => 2 * invK J σ L s h, by internal⟩) _ (fun _ => rfl)]
  refine Ex_mono (respKer_isKer hL hσ hβ) (fun h => ?_) _ _
  have h₄ := st_bound (J := J) (L := L) hσ h
  simp only [invK, IFun.coe_mk]
  by_cases h₅ : (forecastGame J σ L).sel h = s
  · by_cases h₆ : (forecastGame J σ L).st h < 2
    · simp only [h₅, h₆, and_self, ite_true]
      rw [← div_eq_mul_inv, one_le_div h₄.1]; exact h₆.le
    · simp [h₆]
  · simp [h₅]

/-- **The response of the Forecaster** has inner winning weight at least `5/7`. -/
theorem exists_forecaster {W : SeqSet V Bool}
    (hs : ∀ ρ, IsBeh ρ → 15 / 16 < iw (altKer J σ ρ) W Str.nil) :
    ∃ φ, IsBeh φ ∧ 5 / 7 ≤ iw (pairKer φ β) (forecastWin J σ L W) Str.nil := by
  classical
  let G := forecastGame J σ L
  have hκ : IsKer (respKer J σ L β) := respKer_isKer hL hσ hβ
  refine ⟨forecaster G β, forecaster_isBeh (G := G) hL hβ, ?_⟩
  change 5 / 7 ≤ iw (respKer J σ L β) (forecastWin J σ L W) Str.nil
  have hρ := opponent_isBeh (J := J) hL hσ hβ
  let κ' := altKer J σ (opponent J σ L β)
  have hκ' : IsKer κ' := altKer_isKer hσ hρ
  obtain ⟨c, hc, hc'⟩ := exists_cert (hs _ hρ)
  have hTQ := posTree_isTree c
  have hTQ₀ : posTree c Str.nil := posTree_nil.2 (by linarith)
  -- the histories along which `K = 2` or the selected bits stay in the tree
  let T : IFun V (Str V (Bool × Bool)) Prop := ⟨fun h => srec True ⟨fun p => p.2 ∧
    (G.st (p.1.1 ⌢ p.1.2) = 2 ∨ posTree c (G.sel (p.1.1 ⌢ p.1.2))), by internal⟩ h, by internal⟩
  have T_nil : T Str.nil := by simp [T]
  have T_snoc : ∀ h x, T (h ⌢ x) ↔ T h ∧ (G.st (h ⌢ x) = 2 ∨ posTree c (G.sel (h ⌢ x))) :=
    fun h x => by simp [T]
  have hT : IsTree T := fun h x h' => ((T_snoc h x).1 h').1
  have T_good : ∀ h, T h → G.st h = 2 ∨ posTree c (G.sel h) := fun h => by
    induction h using Str.ind with
    | hP => internal
    | nil => intro _; right; rw [StageGame.sel_nil]; exact hTQ₀
    | snoc h x _ => exact fun h' => ((T_snoc h x).1 h').2
  -- first departures from the tree
  let b : IFun V (Str V Bool) R := ⟨fun s => srec 0 ⟨fun p =>
    ind R (posTree c) p.1.1 - ind R (posTree c) (p.1.1 ⌢ p.1.2), by internal⟩ s, by internal⟩
  have b_nil : b Str.nil = 0 := by simp [b]
  have b_snoc : ∀ s a, b (s ⌢ a) = ind R (posTree c) s - ind R (posTree c) (s ⌢ a) :=
    fun s a => by simp [b]
  have b_nonneg : ∀ s, 0 ≤ b s := fun s => by
    induction s using Str.ind with
    | hP => internal
    | nil => rw [b_nil]
    | snoc s a _ =>
      rw [b_snoc]
      by_cases h : posTree c (s ⌢ a)
      · rw [ind_pos h, ind_pos (hTQ s a h), sub_self]
      · rw [ind_neg h, sub_zero]; exact ind_nonneg _ _
  let X : IFun V (Str V (Bool × Bool)) R := ⟨fun h => if G.st h < 2 then 1 else 0, by internal⟩
  have X_nonneg : ∀ h, 0 ≤ X h := fun h => by
    simp only [X, IFun.coe_mk]; split_ifs; exacts [zero_le_one, le_rfl]
  let F : IFun V (Str V (Bool × Bool)) R := ⟨fun h => X h * b (G.sel h), by internal⟩
  let H : IFun V (Str V (Bool × Bool)) R := ⟨fun h => ind R T h + F h, by internal⟩
  -- one stage: a history leaves `T` only by a first departure with `K < 2`
  have h₁ : ∀ n, Ex (respKer J σ L β) (ind R T) (G.tm n) Str.nil ≤
      Ex (respKer J σ L β) H (G.tm (n + 1)) Str.nil := fun n => by
    refine StageGame.le_Ex_stage hκ fun h₀ a₁ _ => ?_
    have H_nonneg : ∀ h, 0 ≤ H h := fun h =>
      add_nonneg (ind_nonneg _ _) (mul_nonneg (X_nonneg _) (b_nonneg _))
    by_cases hT₀ : T h₀
    · rw [ind_pos hT₀]
      have h₂ := Ex_const (g := (⟨fun _ => 1, .const _⟩ : IFun V (Str V (Bool × Bool)) R)) hκ
        (b := 1) (fun _ => rfl) (G.L (G.sel h₀).len) h₀
      rw [← h₂]
      refine StageGame.Ex_stage_mono hκ a₁ T hT₀ (fun h x hc _ h' => (T_snoc h x).2 ⟨h', ?_⟩)
        fun h _ _ _ hc _ h' => ?_
      · rw [StageGame.st_coding hc, StageGame.sel_coding hc]; exact T_good h h'
      · rw [IFun.coe_mk, Ex_one, ← hκ.sum_one h]
        refine Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (hκ.nonneg _ _) ?_
        change 1 ≤ ind R T (h ⌢ x) + X (h ⌢ x) * b (G.sel (h ⌢ x))
        by_cases h₃ : G.st (h ⌢ x) = 2 ∨ posTree c (G.sel (h ⌢ x))
        · rw [ind_pos ((T_snoc h x).2 ⟨h', h₃⟩)]
          exact le_add_of_nonneg_right (mul_nonneg (X_nonneg _) (b_nonneg _))
        · push Not at h₃
          have h₄ : G.st (h ⌢ x) < 2 := lt_of_le_of_ne (st_bound hσ _).2 h₃.1
          have h₅ : G.st h ≠ 2 := fun h₆ => h₃.1 (by
            rw [StageGame.st_select hc]
            change updK J σ _ _ _ (G.st h) = 2
            rw [h₆, updK_two])
          have h₆ := (T_good h h').resolve_left h₅
          have h₇ := h₃.2
          rw [StageGame.sel_select hc] at h₇ ⊢
          rw [b_snoc, ind_pos h₆, ind_neg h₇]
          simp only [X, IFun.coe_mk, h₄, ite_true, sub_zero, mul_one]
          exact le_add_of_nonneg_left (ind_nonneg _ _)
    · rw [ind_neg hT₀]
      refine Ex_nonneg hκ (fun h => Ex_nonneg hκ H_nonneg _ _) _ _
  -- the weight of the departures after `n + 1` stages
  have h₂ : ∀ n, Ex (respKer J σ L β) F (G.tm (n + 1)) Str.nil ≤
      16 / 7 * (Ex κ' (ind R (posTree c)) n Str.nil -
        Ex κ' (ind R (posTree c)) (n + 1) Str.nil) := fun n => by
    refine (StageGame.Ex_selected_le (G := G) (κ' := κ') (m := n + 1) (C := 16 / 7) hκ X_nonneg
      b_nonneg (fun h hl => (StageGame.len_sel_tm hl).1) fun s hl => ?_).trans (le_of_eq ?_)
    · rw [← hl]; exact selected_le hL hσ hβ s
    · congr 1
      rw [Ex_add, Ex_add]
      rw [← Ex_sub (G := Ex κ' b 1) (fun s => ?_)]
      rw [Ex_one, Ex_one]
      simp only [b_snoc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hκ'.sum_one, one_mul]
  -- the weight of the levels of `T`
  have h₃ : ∀ n, 1 - 16 / 7 * (1 - Ex κ' (ind R (posTree c)) n Str.nil) ≤
      Ex (respKer J σ L β) (ind R T) (G.tm n) Str.nil := fun n => by
    induction n using N.ind with
    | hP => internal
    | zero => rw [StageGame.tm_zero, Ex_zero, Ex_zero, ind_pos T_nil, ind_pos hTQ₀]; norm_num
    | succ n ih =>
      have h₄ := h₁ n
      rw [Ex_linear (G := H) (g := ind R T) (g' := F) 1 1
        (fun _ => by simp only [H, IFun.coe_mk]; ring)] at h₄
      linarith [h₂ n]
  refine le_iw_of_tree hκ hT (fun z hz _ => ?_) fun k => ?_
  · by_cases h : ∃ m, G.st (res z m) = 2
    · exact .inl h
    · push Not at h
      refine .inr fun x hx => hc.good x (by simp) fun m _ => ?_
      have h₄ := (T_good _ (hz (G.tm m))).resolve_left (h _)
      have h₅ := hx (G.tm m)
      unfold Pre at h₅
      have h₆ : ((forecastGame J σ L).sel (res z (G.tm m))).len = m :=
        StageGame.exists_len_sel (G := G) z m
      rw [h₆] at h₅
      rw [h₅]; exact posTree_pos h₄
  · refine le_trans ?_ (Ex_ind_anti hκ hT (StageGame.le_tm (G := G) k) _)
    have h₄ := hc.le_Ex_posTree hκ' k
    linarith [h₃ k]

end comparison

/-- **From behavioral to pure strategies.** By binary Blackwell determinacy, a player with a
behavioral strategy of inner winning weight above `15/16` against every opponent has a pure winning
strategy. -/
theorem Strong.pureWin (hI : Interface V R) {W : SeqSet V Bool} (h : Strong R J W) :
    PureWin J W := by
  obtain ⟨σ, hσ, hs⟩ := h
  obtain ⟨L, hL⟩ := exists_lengths V R
  obtain ⟨φ, hφ, hφ'⟩ := hI.uniform (E := forecastWin J σ L W) (b := 5 / 7) (t := 1 / 2)
    (fun β hβ ε hε => by
      obtain ⟨φ, hφ, h⟩ := exists_forecaster hL hσ hβ hs
      exact ⟨φ, hφ, by linarith⟩) (by norm_num)
  exact pureWin_of_forecaster hσ hφ hφ'

/-- **Determinacy of the games on `ω`** follows from binary Blackwell determinacy. -/
theorem determinacy_omega (hI : Interface V R) (B : SeqSet V (N V)) :
    PureWin true B ∨ PureWin false (compl B) :=
  integer_games (fun A => (exists_strong hI A).imp (Strong.pureWin hI) (Strong.pureWin hI)) B

end Blackwell
