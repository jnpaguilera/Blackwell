import Blackwell.Forecasting

/-!
# Mixing two neighboring forecasts

Suppose that after the forecast with code `k` the next bit is `0` with probability `r(k)`. Then a
mixture of at most two neighboring forecasts makes, for both bits `a`, the mean of
`(probability of a) / (forecast probability of a)` at most `(1 - η)⁻¹`. The codes and the weights
are given by explicit rules, so they are internal functions of all data. The use of neighboring
forecasts is related to D. P. Foster and S. Hart, *Forecast hedging and calibration*.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {α : Type*} [ICode V α]

/-- The first code at which the bit `0` is at most as probable as forecast, or the last code. -/
noncomputable def crossing (η : R) (L : N V) (r : IFun V (N V) R) : N V :=
  N.least fun k => r k ≤ grid η k ∨ L ≤ k

/-- The predecessor of a natural number. -/
noncomputable def predN (n : N V) : N V := N.least fun k => n ≤ k + 1

open Classical in
/-- The smaller of the codes that are used. -/
noncomputable def mixCode (η : R) (L : N V) (r : IFun V (N V) R) : N V :=
  if crossing η L r = 0 ∨ grid η (crossing η L r) < r (crossing η L r) then crossing η L r
  else predN (crossing η L r)

open Classical in
/-- The probability of the smaller code. -/
noncomputable def mixProb (η : R) (L : N V) (r : IFun V (N V) R) : R :=
  if crossing η L r = 0 ∨ grid η (crossing η L r) < r (crossing η L r) then 1
  else (grid η (crossing η L r) - r (crossing η L r)) /
    ((r (predN (crossing η L r)) - grid η (predN (crossing η L r))) +
      (grid η (crossing η L r) - r (crossing η L r)))

lemma Internal.crossing {f : α → R} {g : α → N V} {h : α → IFun V (N V) R} (hf : Internal V f)
    (hg : Internal V g) (hh : Internal V h) :
    Internal V fun x => crossing (f x) (g x) (h x) := by unfold Blackwell.crossing; internal

lemma Internal.predN {f : α → N V} (hf : Internal V f) : Internal V fun x => predN (f x) := by
  unfold Blackwell.predN; internal

attribute [internal] Internal.crossing Internal.predN

lemma Internal.mixCode {f : α → R} {g : α → N V} {h : α → IFun V (N V) R} (hf : Internal V f)
    (hg : Internal V g) (hh : Internal V h) : Internal V fun x => mixCode (f x) (g x) (h x) := by
  classical
  unfold Blackwell.mixCode; internal

lemma Internal.mixProb {f : α → R} {g : α → N V} {h : α → IFun V (N V) R} (hf : Internal V f)
    (hg : Internal V g) (hh : Internal V h) : Internal V fun x => mixProb (f x) (g x) (h x) := by
  classical
  unfold Blackwell.mixProb; internal

attribute [internal] Internal.mixCode Internal.mixProb

lemma predN_add_one (n : N V) : predN (n + 1) = n := by
  obtain ⟨h₁, h₂⟩ := N.least_spec (P := fun k : N V => n + 1 ≤ k + 1) (by internal) ⟨n, le_rfl⟩
  refine le_antisymm (not_lt.1 fun h => h₂ n h le_rfl) ?_
  exact le_of_add_le_add_right h₁

lemma grid_zero {η : R} (hη : η ≤ 1 / 2) : grid η (0 : N V) = η := by
  unfold grid; rw [ncast_zero, zero_mul, add_zero]; exact min_eq_right (by linarith)

lemma grid_step {η : R} (k : N V) :
    grid η k ≤ grid η (k + 1) ∧ grid η (k + 1) ≤ grid η k + η ^ 2 := by
  unfold grid; rw [ncast_add_one]
  have := sq_nonneg η
  constructor
  · exact min_le_min le_rfl (by linarith)
  · rw [← min_add_add_right]; exact min_le_min (by linarith) (by linarith)

lemma grid_last {η : R} (hη₀ : 0 < η) {L : N V} (hL : 1 ≤ ncast R L * η ^ 2) :
    grid η L = 1 - η := min_eq_left (by linarith)

/-- The estimate for two forecasts `q ≤ q' ≤ q + η²` in `[η, 1 - η]`, mixed so that the mean of
`r - q` vanishes. -/
lemma two_point {η q q' r r' θ : R} (hη₀ : 0 < η) (hη : η ≤ 1 / 2) (hq : η ≤ q) (hqq : q ≤ q')
    (hqq' : q' ≤ q + η ^ 2) (hq' : q' ≤ 1 - η) (hr₀ : 0 ≤ r') (hr₁ : r ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (h : θ * (r - q) = (1 - θ) * (q' - r')) :
    θ * (r / q) + (1 - θ) * (r' / q') ≤ (1 - η)⁻¹ ∧
      θ * ((1 - r) / (1 - q)) + (1 - θ) * ((1 - r') / (1 - q')) ≤ (1 - η)⁻¹ := by
  have hη₁ : 0 < 1 - η := by linarith
  have h₀ : 1 + η ≤ (1 - η)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hη₁, ← one_div, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg η]
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < 1 - q' := by linarith
  constructor
  · refine le_trans ?_ h₀
    have h₁ : (1 - θ) * (r' / q') ≤ (1 - θ) * (r' / q) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr₀ hq₀ hqq) (by linarith)
    have h₂ : θ * (r / q) + (1 - θ) * (r' / q) = (q + (1 - θ) * (q' - q)) / q := by
      field_simp; linarith
    have h₃ : (q + (1 - θ) * (q' - q)) / q ≤ 1 + η := by
      rw [div_le_iff₀ hq₀]
      nlinarith [mul_nonneg hθ₀ (sub_nonneg.2 hqq), mul_le_mul_of_nonneg_left hq hη₀.le]
    linarith
  · refine le_trans ?_ h₀
    have h₁ : θ * ((1 - r) / (1 - q)) ≤ θ * ((1 - r) / (1 - q')) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) hq₁ (by linarith)) hθ₀
    have h₂ : θ * ((1 - r) / (1 - q')) + (1 - θ) * ((1 - r') / (1 - q')) =
        ((1 - q') + θ * (q' - q)) / (1 - q') := by
      field_simp; linarith
    have h₃ : ((1 - q') + θ * (q' - q)) / (1 - q') ≤ 1 + η := by
      rw [div_le_iff₀ hq₁]
      have : η ≤ 1 - q' := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hθ₁) (sub_nonneg.2 hqq),
        mul_le_mul_of_nonneg_left this hη₀.le]
    linarith

/-- **Choosing a distribution on forecasts.** -/
theorem mix_spec {η : R} {L : N V} {r : IFun V (N V) R} (hη₀ : 0 < η) (hη : η ≤ 1 / 2)
    (hL : 1 ≤ ncast R L * η ^ 2) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) :
    (0 ≤ mixProb η L r ∧ mixProb η L r ≤ 1) ∧ mixCode η L r ≤ L ∧
      (mixProb η L r = 1 ∨ mixCode η L r + 1 ≤ L) ∧
      mixProb η L r * (r (mixCode η L r) / fore η (mixCode η L r) false) +
        (1 - mixProb η L r) * (r (mixCode η L r + 1) / fore η (mixCode η L r + 1) false) ≤
          (1 - η)⁻¹ ∧
      mixProb η L r * ((1 - r (mixCode η L r)) / fore η (mixCode η L r) true) +
        (1 - mixProb η L r) * ((1 - r (mixCode η L r + 1)) / fore η (mixCode η L r + 1) true) ≤
          (1 - η)⁻¹ := by
  have hη₁ : 0 < 1 - η := by linarith
  obtain ⟨h₁, h₂⟩ := N.least_spec (P := fun k => r k ≤ grid η k ∨ L ≤ k) (by internal)
    ⟨L, .inr le_rfl⟩
  have h₃ : crossing η L r ≤ L := not_lt.1 fun h => h₂ L h (.inr le_rfl)
  change r (crossing η L r) ≤ grid η (crossing η L r) ∨ L ≤ crossing η L r at h₁
  change ∀ m < crossing η L r, ¬ (r m ≤ grid η m ∨ L ≤ m) at h₂
  by_cases hc : crossing η L r = 0 ∨ grid η (crossing η L r) < r (crossing η L r)
  · have e₁ : mixCode η L r = crossing η L r := by simp only [mixCode, hc, ite_true]
    have e₂ : mixProb η L r = 1 := by simp only [mixProb, hc, ite_true]
    rw [e₁, e₂]
    refine ⟨⟨zero_le_one, le_rfl⟩, h₃, .inl rfl, ?_⟩
    simp only [one_mul, sub_self, zero_mul, add_zero]
    change r _ / grid η _ ≤ _ ∧ (1 - r _) / (1 - grid η _) ≤ _
    have h₄ : 1 ≤ (1 - η)⁻¹ := (one_le_inv₀ hη₁).2 (by linarith)
    by_cases h₅ : grid η (crossing η L r) < r (crossing η L r)
    · -- the last code
      have h₆ : crossing η L r = L :=
        le_antisymm h₃ (h₁.resolve_left (not_le.2 h₅))
      rw [h₆, grid_last hη₀ hL] at h₅ ⊢
      refine ⟨?_, le_trans ?_ h₄⟩
      · rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 hη₁.le) (hr L).2
      · rw [sub_sub_cancel, div_le_one hη₀]; linarith
    · -- the first code
      have h₆ : crossing η L r = 0 := hc.resolve_right h₅
      rw [h₆, grid_zero hη] at h₅ ⊢
      refine ⟨le_trans ((div_le_one hη₀).2 (not_lt.1 h₅)) h₄, ?_⟩
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 hη₁.le) (by linarith [(hr 0).1])
  · have e₁ : mixCode η L r = predN (crossing η L r) := by simp only [mixCode, hc, ite_false]
    have e₂ : mixProb η L r = (grid η (crossing η L r) - r (crossing η L r)) /
        ((r (predN (crossing η L r)) - grid η (predN (crossing η L r))) +
          (grid η (crossing η L r) - r (crossing η L r))) := by
      simp only [mixProb, hc, ite_false]
    push Not at hc
    obtain ⟨k, hk⟩ := (N.eq_zero_or_succ (crossing η L r)).resolve_left hc.1
    rw [e₁, e₂, hk, predN_add_one]
    rw [hk] at h₂ h₃ hc
    have h₄ := h₂ k (N.lt_add_one' k)
    push Not at h₄
    have h₅ : 0 < r k - grid η k := sub_pos.2 h₄.1
    have h₆ : 0 ≤ grid η (k + 1) - r (k + 1) := sub_nonneg.2 hc.2
    have h₇ : 0 < r k - grid η k + (grid η (k + 1) - r (k + 1)) := by linarith
    have hθ₀ := div_nonneg h₆ h₇.le
    have hθ₁ : (grid η (k + 1) - r (k + 1)) /
        (r k - grid η k + (grid η (k + 1) - r (k + 1))) ≤ 1 := (div_le_one h₇).2 (by linarith)
    refine ⟨⟨hθ₀, hθ₁⟩, (N.lt_add_one' k).le.trans h₃, .inr h₃, ?_⟩
    have hθ : (grid η (k + 1) - r (k + 1)) / (r k - grid η k + (grid η (k + 1) - r (k + 1))) *
        (r k - grid η k) = (1 - (grid η (k + 1) - r (k + 1)) /
          (r k - grid η k + (grid η (k + 1) - r (k + 1)))) * (grid η (k + 1) - r (k + 1)) := by
      field_simp; ring
    exact two_point (q := grid η k) (q' := grid η (k + 1)) hη₀ hη (le_grid hη k) (grid_step k).1
      (grid_step k).2 (grid_le η _) (hr _).1 (hr _).2 hθ₀ hθ₁ hθ

end Blackwell
