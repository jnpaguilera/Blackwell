import Blackwell.Stages
import Blackwell.ZeroOne

/-!
# The forecasting game

Let `σ` be a behavioral strategy of the player `J` in an alternating game that `J` wins on `W ⊆
2^ω`. In the forecasting game player I is the *Forecaster* and player II the *Challenger*. The
Challenger supplies all bits of a play `x` of the original game, one in each stage. Before that, the
Forecaster announces a forecast `(q(0), q(1))` for the next bit. A number `K`, which is `1` at the
beginning, is multiplied by `q(a) / σ(s)(a)` when it is the turn of `J` at `s = x ↾ n` and `a` is
the next bit, and it is replaced by `2` as soon as it would reach `2`. The Forecaster wins if `x ∈
W` or if `K` reaches `2`.

The forecasts of stage `n` come from a finite grid of mesh `δₙ²`, where `δₙ = 2^{-n-4}`.

This file contains the rules and the second half of the argument (`pureWin_of_forecaster`): if one
strategy of the Forecaster has inner winning weight above `1/2` against every Challenger, then `J`
has a pure winning strategy. For a finite sequence `s` let `M(s)` be the mean of `K` when the
Challenger is prescribed to supply `s`. At turns of `J` some bit does not increase `M`. The pure
strategy of `J` takes the least such bit of positive probability. Along each play `x` that follows
it the mean of `K` is at most `1`, so `K = 2` has probability at most `1/2`, and therefore `x ∈ W`.
The method of testing one forecasting strategy against prescribed outcomes is that of E. Shmaya,
*Many inspections are manipulable*.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {α : Type*} [ICode V α]

lemma Internal.nmin {f g : α → N V} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => min (f x) (g x) := by
  classical
  simp only [min_def]; internal

attribute [internal] Internal.nmin

/-! ### Precisions -/

/-- The precision `δₙ = 2^{-n-4}` of stage `n`. -/
noncomputable def prec (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R]
    [IReal V R] (n : N V) : R := ipow (1 / 2) n / 16

lemma Internal.prec {f : α → N V} (hf : Internal V f) : Internal V fun x => prec R (f x) := by
  unfold Blackwell.prec; internal

attribute [internal] Internal.prec

lemma prec_pos (n : N V) : 0 < prec R n := by
  unfold prec; linarith [ipow_half_pos (R := R) n]

lemma prec_zero : prec R (0 : N V) = 1 / 16 := by simp [prec]

lemma two_mul_prec (n : N V) : 2 * prec R (n + 1) = prec R n := by
  unfold prec; rw [ipow_add_one]; ring

lemma prec_le (n : N V) : prec R n ≤ 1 / 16 := by
  induction n using N.ind with
  | hP => internal
  | zero => rw [prec_zero]
  | succ n ih => linarith [two_mul_prec (R := R) n, prec_pos (R := R) (n + 1)]

/-- There is a sequence of natural numbers `L(n)` with `1 ≤ L(n) · δₙ²`. -/
lemma exists_lengths (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (R : Type v)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R] :
    ∃ L : IFun V (N V) (N V), ∀ n, 1 ≤ ncast R (L n) * prec R n ^ 2 := by
  refine ⟨⟨fun n => N.least fun k => 1 ≤ ncast R k * prec R n ^ 2, by internal⟩, fun n => ?_⟩
  have hp := prec_pos (R := R) n
  refine (N.least_spec (P := fun k : N V => 1 ≤ ncast R k * prec R n ^ 2) (by internal) ?_).1
  obtain ⟨k, hk⟩ := exists_ncast_gt (V := V) ((prec R n ^ 2)⁻¹)
  exact ⟨k, ((inv_lt_iff_one_lt_mul₀ (by positivity)).1 hk).le⟩

/-! ### Forecasts -/

/-- The forecast probability of the bit `0` with code `k`: the points `η, η + η², η + 2η², …`, up to
`1 - η`. -/
noncomputable def grid (η : R) (k : N V) : R := min (1 - η) (η + ncast R k * η ^ 2)

/-- The forecast probability of the bit `a`. -/
noncomputable def fore (η : R) (k : N V) (a : Bool) : R := cond a (1 - grid η k) (grid η k)

lemma Internal.grid {f : α → R} {g : α → N V} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => grid (f x) (g x) := by unfold Blackwell.grid; internal

attribute [internal] Internal.grid

lemma Internal.fore {f : α → R} {g : α → N V} {h : α → Bool} (hf : Internal V f)
    (hg : Internal V g) (hh : Internal V h) : Internal V fun x => fore (f x) (g x) (h x) := by
  unfold Blackwell.fore; internal

attribute [internal] Internal.fore

lemma grid_le (η : R) (k : N V) : grid η k ≤ 1 - η := min_le_left _ _

lemma le_grid {η : R} (hη : η ≤ 1 / 2) (k : N V) : η ≤ grid η k :=
  le_min (by linarith) (by linarith [mul_nonneg (ncast_nonneg (R := R) k) (sq_nonneg η)])

lemma fore_pos {η : R} (hη₀ : 0 < η) (hη : η ≤ 1 / 2) (k : N V) (a : Bool) : 0 < fore η k a := by
  cases a
  · exact hη₀.trans_le (le_grid hη k)
  · change 0 < 1 - grid η k
    linarith [grid_le η k]

lemma fore_sum (η : R) (k : N V) : fore η k false + fore η k true = 1 := by simp [fore]

/-! ### The game -/

open Classical in
/-- The new value of `K` after the bits `s`, the code `k` and the next bit `a`. -/
noncomputable def updK (J : Bool) (σ : IFun V (Str V Bool × Bool) R) (s : Str V Bool) (k : N V)
    (a : Bool) (K : R) : R :=
  if K = 2 then 2 else if turn s ≠ J then K else if σ (s, a) = 0 then 2
  else min 2 (K * fore (prec R s.len) k a / σ (s, a))

lemma Internal.updK {J : Bool} {σ : IFun V (Str V Bool × Bool) R} {f₁ : α → Str V Bool}
    {f₂ : α → N V} {f₃ : α → Bool} {f₄ : α → R} (h₁ : Internal V f₁) (h₂ : Internal V f₂)
    (h₃ : Internal V f₃) (h₄ : Internal V f₄) :
    Internal V fun x => updK J σ (f₁ x) (f₂ x) (f₃ x) (f₄ x) := by
  classical
  unfold Blackwell.updK; internal

attribute [internal] Internal.updK

/-- The rules of the forecasting game. The state is the number `K`. -/
noncomputable def forecastGame (J : Bool) (σ : IFun V (Str V Bool × Bool) R)
    (L : IFun V (N V) (N V)) : StageGame V R where
  L := L
  upd := ⟨fun q => updK J σ q.1 q.2.1 q.2.2.1 q.2.2.2, by internal⟩
  init := 1

variable {J : Bool} {σ : IFun V (Str V Bool × Bool) R} {L : IFun V (N V) (N V)}

@[simp] lemma forecastGame_L : (forecastGame J σ L).L = L := rfl
@[simp] lemma forecastGame_init : (forecastGame J σ L).init = 1 := rfl
lemma forecastGame_upd (s : Str V Bool) (k : N V) (a : Bool) (K : R) :
    (forecastGame J σ L).upd (s, k, a, K) = updK J σ s k a K := rfl

/-- The winning set of the Forecaster: `K` reaches `2`, or the selected bits form an element of
`W`. -/
noncomputable def forecastWin (J : Bool) (σ : IFun V (Str V Bool × Bool) R)
    (L : IFun V (N V) (N V)) (W : SeqSet V Bool) : SeqSet V (Bool × Bool) :=
  ⟨fun z => (∃ m, (forecastGame J σ L).st (res z m) = 2) ∨
    ∀ x, (∀ m, Pre ((forecastGame J σ L).sel (res z m)) x) → W x, by internal⟩

/-- The values of `K` that can occur. -/
def boundK (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (R : Type v) [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R] :
    IFun V (Str V Bool × R) Prop := ⟨fun q => 0 < q.2 ∧ q.2 ≤ 2, by internal⟩

@[simp] lemma updK_two (s : Str V Bool) (k : N V) (a : Bool) : updK J σ s k a 2 = 2 := by
  simp [updK]

lemma updK_other {s : Str V Bool} (hs : turn s ≠ J) (k : N V) (a : Bool) (K : R) :
    updK J σ s k a K = K := by
  unfold updK
  split_ifs with h
  · exact h.symm
  · rfl

lemma updK_zero {s : Str V Bool} {a : Bool} (hs : turn s = J) (ha : σ (s, a) = 0) (k : N V)
    (K : R) : updK J σ s k a K = 2 := by simp [updK, hs, ha]

lemma updK_pos {s : Str V Bool} {a : Bool} (hs : turn s = J) (ha : σ (s, a) ≠ 0) (k : N V) {K : R}
    (hK : K ≠ 2) : updK J σ s k a K = min 2 (K * fore (prec R s.len) k a / σ (s, a)) := by
  simp [updK, hs, ha, hK]

lemma prec_le_half (n : N V) : prec R n ≤ 1 / 2 := (prec_le n).trans (by norm_num)

lemma boundK_init : boundK V R (Str.nil, (forecastGame J σ L).init) :=
  ⟨by norm_num [forecastGame], by norm_num [forecastGame]⟩

lemma boundK_upd (hσ : IsBeh σ) (s : Str V Bool) (k : N V) (a : Bool) (K : R)
    (hK : boundK V R (s, K)) :
    boundK V R (s ⌢ a, (forecastGame J σ L).upd (s, k, a, K)) := by
  obtain ⟨h₀, h₂⟩ : 0 < K ∧ K ≤ 2 := hK
  change 0 < updK J σ s k a K ∧ updK J σ s k a K ≤ 2
  by_cases hs : turn s = J
  · by_cases hK2 : K = 2
    · subst hK2; rw [updK_two]; norm_num
    · by_cases ha : σ (s, a) = 0
      · rw [updK_zero hs ha]; norm_num
      · rw [updK_pos hs ha k hK2]
        have h₁ := fore_pos (prec_pos s.len) (prec_le_half (R := R) s.len) k a
        have h₃ : 0 < σ (s, a) := lt_of_le_of_ne (hσ.nonneg _ _) (Ne.symm ha)
        exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
  · rw [updK_other hs]; exact ⟨h₀, h₂⟩

lemma st_bound (hσ : IsBeh σ) (h : Str V (Bool × Bool)) :
    0 < (forecastGame J σ L).st h ∧ (forecastGame J σ L).st h ≤ 2 :=
  (StageGame.reach boundK_init (fun s c b x hx _ => boundK_upd hσ s c b x hx) h).1

/-- **From one forecasting strategy to a pure strategy.** -/
theorem pureWin_of_forecaster {W : SeqSet V Bool} (hσ : IsBeh σ)
    {φ : IFun V (Str V (Bool × Bool) × Bool) R} (hφ : IsBeh φ)
    (hw : ∀ β, IsBeh β → 1 / 2 < iw (pairKer φ β) (forecastWin J σ L W) Str.nil) :
    PureWin J W := by
  classical
  let G := forecastGame J σ L
  let alive : IFun V (Str V Bool × R) Prop := ⟨fun q => q.2 ≠ 2, by internal⟩
  have hI : ∀ s c b x, boundK V R (s, x) → c ≤ G.L s.len →
      boundK V R (s ⌢ b, G.upd (s, c, b, x)) := fun s c b x hx _ => boundK_upd hσ s c b x hx
  obtain ⟨Mn, hM₀, hM, hstep⟩ := StageGame.exists_mean (G := G) (I := boundK V R) boundK_init hI hφ
    ⟨fun K => K, by internal⟩
  -- at turns of `J` the mean does not increase on average
  have step_J : ∀ s, turn s = J →
      σ (s, false) * Mn (s ⌢ false) + σ (s, true) * Mn (s ⌢ true) ≤ Mn s := fun s hs => by
    refine hstep s (σ (s, false)) (σ (s, true)) (hσ.nonneg _ _) (hσ.nonneg _ _) (hσ.sum_one s) ?_
    rintro k K - ⟨hK₀, hK₂⟩
    simp only at hK₀ hK₂
    simp only [IFun.coe_mk, G, forecastGame_upd]
    by_cases hK : K = 2
    · simp only [hK, updK_two]; linarith [hσ.sum_one s]
    · have key : ∀ a, σ (s, a) * updK J σ s k a K ≤ K * fore (prec R s.len) k a := fun a => by
        have hf := (fore_pos (prec_pos s.len) (prec_le_half (R := R) s.len) k a).le
        by_cases ha : σ (s, a) = 0
        · rw [ha, zero_mul]; positivity
        · have ha' : 0 < σ (s, a) := lt_of_le_of_ne (hσ.nonneg _ _) (Ne.symm ha)
          rw [updK_pos hs ha k hK]
          calc σ (s, a) * min 2 (K * fore (prec R s.len) k a / σ (s, a)) ≤
              σ (s, a) * (K * fore (prec R s.len) k a / σ (s, a)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) ha'.le
            _ = _ := by field_simp
      have h₁ := fore_sum (prec R s.len) k
      have h₂ : K * fore (prec R s.len) k false + K * fore (prec R s.len) k true = K := by
        rw [← mul_add, h₁, mul_one]
      linarith [key false, key true]
  -- at the other turns it does not change
  have step_other : ∀ s, turn s ≠ J → ∀ a, Mn (s ⌢ a) ≤ Mn s := fun s hs a => by
    cases a with
    | false =>
      have := hstep s 1 0 zero_le_one le_rfl (by norm_num)
        fun k K _ _ => by simp [G, forecastGame_upd, updK_other hs]
      linarith
    | true =>
      have := hstep s 0 1 le_rfl zero_le_one (by norm_num)
        fun k K _ _ => by simp [G, forecastGame_upd, updK_other hs]
      linarith
  -- the least suitable bit
  refine ⟨⟨fun s => if 0 < σ (s, false) ∧ Mn (s ⌢ false) ≤ Mn s then false else true,
    by internal⟩, fun x hx => ?_⟩
  have hle : ∀ n, Mn (res x n) ≤ 1 := fun n => by
    induction n using N.ind with
    | hP => internal
    | zero => rw [res_zero, hM₀]; exact le_rfl
    | succ n ih =>
      rw [res_succ]
      refine le_trans ?_ ih
      by_cases hs : turn (res x n) = J
      · have h₁ := step_J _ hs
        have h₂ := hσ.sum_one (res x n)
        have h₃ := hσ.nonneg (res x n) false
        have h₄ := hσ.nonneg (res x n) true
        rw [hx n hs]
        simp only [IFun.coe_mk]
        by_cases h : 0 < σ (res x n, false) ∧ Mn (res x n ⌢ false) ≤ Mn (res x n)
        · rw [ite_eq_left h]; exact h.2
        · rw [ite_eq_right h]
          by_contra hn
          push Not at hn
          generalize σ (res x n, false) = p₀ at *
          generalize σ (res x n, true) = p₁ at *
          obtain rfl : p₁ = 1 - p₀ := by linarith
          rcases h₃.eq_or_lt with h₅ | h₅
          · rw [← h₅] at h₁; linarith
          · have h₆ : Mn (res x n) < Mn (res x n ⌢ false) := not_le.1 fun h' => h ⟨h₅, h'⟩
            nlinarith [mul_pos h₅ (sub_pos.2 h₆), mul_nonneg h₄ (sub_nonneg.2 hn.le)]
      · exact step_other _ hs _
  by_contra hW
  have h₁ := StageGame.iw_le_of_mean (G := G) (I := boundK V R) (alive := alive) boundK_init hI
    (fun s c b K _ _ h (h' : K = 2) => h (by
      change updK J σ s c b K = 2
      rw [h', updK_two])) hφ (f := ⟨fun K => K, by internal⟩) (θ := 1 / 2) (B := 1) (by norm_num)
    (fun s K hK => ⟨(show 0 < K ∧ K ≤ 2 from hK).1.le, fun h => by
      have : K = 2 := not_not.1 h
      simp only [IFun.coe_mk, this]; norm_num⟩) (x := x) (fun n => by rw [hM]; exact hle n)
    (E := forecastWin J σ L W) fun z hz hz' hE => by
      rcases hE with ⟨m, hm⟩ | h
      · exact hz' m hm
      · exact hW (h x hz)
  linarith [hw _ (pureB_isBeh (R := R) (G.presc x))]

end Blackwell
