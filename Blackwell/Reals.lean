import Blackwell.Strings

/-!
# Complete ordered fields in a model

`IReal V R` says that `R` is an ordered field coded in `V`, that its operations and its order are
internal, and that every nonempty bounded property **which is internal** has a least upper bound.
-/

universe u v v₁ v₂

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The default value of a unique description in a field is `0`. -/
instance (priority := 10) {R : Type*} [Field R] : Inhabited R := ⟨0⟩

variable (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `R` is a complete ordered field in the sense of `V`. -/
class IReal (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] : Prop where
  add_internal : Internal V fun p : R × R => p.1 + p.2
  mul_internal : Internal V fun p : R × R => p.1 * p.2
  le_internal : Internal V fun p : R × R => p.1 ≤ p.2
  exists_lub : ∀ P : R → Prop, Internal V P → (∃ x, P x) → (∃ b, ∀ x, P x → x ≤ b) →
    ∃ s, IsLUB {x | P x} s

variable {V}
set_option linter.unusedSectionVars false
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {α : Type v₁} [ICode V α] {β : Type v₂} [ICode V β]

section
variable {f g : α → R}

lemma Internal.radd (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x + g x :=
  Internal.comp₂ (f := (· + ·)) IReal.add_internal hf hg

lemma Internal.rmul (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x * g x :=
  Internal.comp₂ (f := (· * ·)) IReal.mul_internal hf hg

lemma Internal.rle (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x ≤ g x :=
  Internal.comp₂ (f := (· ≤ ·)) IReal.le_internal hf hg

attribute [internal] Internal.radd Internal.rmul Internal.rle

lemma Internal.rlt (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x < g x := by
  simp only [← not_le]; internal

lemma Internal.rneg (hf : Internal V f) : Internal V fun x => - f x := by
  refine .of_graph' (fun x y => f x + y = 0) ?_ fun x y => ?_
  · have := hf.comp (Internal.fst' (V := V) (α := α) (β := R)); internal
  · rw [add_comm]; exact eq_neg_iff_add_eq_zero.symm

attribute [internal] Internal.rlt Internal.rneg

lemma Internal.rsub (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x - g x := by
  simp only [sub_eq_add_neg]; internal

lemma Internal.rinv (hf : Internal V f) : Internal V fun x => (f x)⁻¹ := by
  refine .of_graph' (fun x y => (f x = 0 ∧ y = 0) ∨ f x * y = 1) ?_ fun x y => ?_
  · internal
  · by_cases h : f x = 0
    · simp [h]
    · simp only [h, false_and, false_or]
      exact ⟨fun hy => (inv_eq_of_mul_eq_one_right hy).symm, fun hy => hy ▸ mul_inv_cancel₀ h⟩

attribute [internal] Internal.rsub Internal.rinv

lemma Internal.rdiv (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x / g x := by
  simp only [div_eq_mul_inv]; internal

lemma Internal.rmax (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => max (f x) (g x) := by
  classical
  simp only [max_def]; internal

lemma Internal.rmin (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => min (f x) (g x) := by
  classical
  simp only [min_def]; internal

lemma Internal.rpow (hf : Internal V f) (n : ℕ) : Internal V fun x => f x ^ n := by
  induction n with
  | zero => simp only [pow_zero]; internal
  | succ n ih => simp only [pow_succ]; exact ih.rmul hf

attribute [internal] Internal.rdiv Internal.rmax Internal.rmin Internal.rpow

/-- A sum over a standard finite type, such as `Bool`. -/
lemma Internal.sum {ι : Type*} (s : Finset ι) {f : α → ι → R}
    (hf : ∀ i, Internal V fun x => f x i) : Internal V fun x => ∑ i ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; internal
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).radd ih

attribute [internal] Internal.sum

end

/-! ### Suprema and infima -/

/-- The least upper bound of an internal property, if there is one; otherwise `0`. -/
noncomputable def isup (P : R → Prop) : R := ithe fun s => (∀ x, P x → x ≤ s) ∧
  ∀ b, (∀ x, P x → x ≤ b) → s ≤ b

lemma isup_spec {P : R → Prop} (hP : Internal V P) (h : ∃ x, P x) (hb : ∃ b, ∀ x, P x → x ≤ b) :
    (∀ x, P x → x ≤ isup P) ∧ ∀ b, (∀ x, P x → x ≤ b) → isup P ≤ b := by
  obtain ⟨s, hs⟩ := IReal.exists_lub P hP h hb
  have h₁ : (∀ x, P x → x ≤ s) ∧ ∀ b, (∀ x, P x → x ≤ b) → s ≤ b :=
    ⟨fun x hx => hs.1 hx, fun b hb => hs.2 fun x hx => hb x hx⟩
  exact ithe_spec (P := fun s => (∀ x, P x → x ≤ s) ∧ ∀ b, (∀ x, P x → x ≤ b) → s ≤ b)
    ⟨s, h₁, fun t ht => le_antisymm (ht.2 s h₁.1) (h₁.2 t ht.1)⟩

lemma Internal.isup {P : α → R → Prop} (hP : Internal V fun p : α × R => P p.1 p.2) :
    Internal V fun x => isup (P x) := by
  unfold Blackwell.isup; internal

/-- The greatest lower bound of an internal property, if there is one; otherwise `0`. -/
noncomputable def iinf (P : R → Prop) : R := - isup fun x => P (-x)

lemma iinf_spec {P : R → Prop} (hP : Internal V P) (h : ∃ x, P x) (hb : ∃ b, ∀ x, P x → b ≤ x) :
    (∀ x, P x → iinf P ≤ x) ∧ ∀ b, (∀ x, P x → b ≤ x) → b ≤ iinf P := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨b, hb⟩ := hb
  have hP' : Internal V fun x => P (-x) := hP.comp (by internal)
  obtain ⟨h₁, h₂⟩ := isup_spec hP' ⟨-x, by simpa using hx⟩
    ⟨-b, fun y hy => by linarith [hb _ hy]⟩
  refine ⟨fun x hx => ?_, fun b hb => ?_⟩
  · have := h₁ (-x) (by simpa using hx)
    unfold iinf; linarith
  · have := h₂ (-b) fun y hy => by linarith [hb _ hy]
    unfold iinf; linarith

lemma Internal.iinf {P : α → R → Prop} (hP : Internal V fun p : α × R => P p.1 p.2) :
    Internal V fun x => iinf (P x) := by
  unfold Blackwell.iinf
  refine Internal.rneg (Internal.isup (P := fun x y => P x (-y)) ?_)
  exact hP.comp (g := fun p : α × R => (p.1, -p.2)) (by internal)

attribute [internal] Internal.isup Internal.iinf

/-! ### Natural numbers as elements of the field -/

variable (R) in
/-- The number of `R` that corresponds to a natural number of `V`. -/
noncomputable def ncast (n : N V) : R := nrec 0 ⟨fun p => p.2 + 1, by internal⟩ n

@[simp] lemma ncast_zero : ncast R (0 : N V) = 0 := nrec_zero

@[simp] lemma ncast_add_one (n : N V) : ncast R (n + 1) = ncast R n + 1 := by
  rw [← N.succ_eq]; exact nrec_succ n

lemma Internal.ncast {f : α → N V} (hf : Internal V f) : Internal V fun x => ncast R (f x) := by
  unfold Blackwell.ncast; internal

attribute [internal] Internal.ncast

lemma ncast_nonneg (n : N V) : 0 ≤ ncast R n := by
  induction n using N.ind with
  | hP => internal
  | zero => simp
  | succ n ih => rw [ncast_add_one]; linarith

/-- The field is archimedean in the sense of `V`. -/
theorem exists_ncast_gt (x : R) : ∃ n : N V, x < ncast R n := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := IReal.exists_lub (V := V) (fun y : R => ∃ n : N V, y = ncast R n)
    (by internal) ⟨0, 0, by simp⟩ ⟨x, by rintro _ ⟨n, rfl⟩; exact h n⟩
  have : s ≤ s - 1 := hs.2 (by
    rintro _ ⟨n, rfl⟩
    have := hs.1 ⟨n + 1, rfl⟩
    rw [ncast_add_one] at this; linarith)
  linarith

/-- `r ^ n` for a natural number `n` of `V`. -/
noncomputable def ipow (r : R) (n : N V) : R := nrec 1 ⟨fun p => p.2 * r, by internal⟩ n

@[simp] lemma ipow_zero (r : R) : ipow r (0 : N V) = 1 := nrec_zero

@[simp] lemma ipow_add_one (r : R) (n : N V) : ipow r (n + 1) = ipow r n * r := by
  rw [← N.succ_eq]; exact nrec_succ n

lemma Internal.ipow {f : α → R} {n : α → N V} (hf : Internal V f) (hn : Internal V n) :
    Internal V fun x => ipow (f x) (n x) := by
  unfold Blackwell.ipow; internal

attribute [internal] Internal.ipow

/-- `n · 2⁻ⁿ < 1`, in a form without products. -/
lemma ncast_lt_ipow (n : N V) : ncast R n < (ipow (1 / 2 : R) n)⁻¹ := by
  induction n using N.ind with
  | hP => internal
  | zero => simp
  | succ n ih =>
    have h₁ : (1 : R) ≤ (ipow (1 / 2 : R) n)⁻¹ := by
      clear ih
      induction n using N.ind with
      | hP => internal
      | zero => simp
      | succ n ih => rw [ipow_add_one, mul_inv]; norm_num; linarith
    rw [ncast_add_one, ipow_add_one, mul_inv]
    norm_num
    linarith

lemma ipow_half_pos (n : N V) : 0 < ipow (1 / 2 : R) n := by
  induction n using N.ind with
  | hP => internal
  | zero => simp
  | succ n ih => rw [ipow_add_one]; positivity

/-- The powers of `1/2` become arbitrarily small. -/
theorem exists_ipow_lt {ε : R} (hε : 0 < ε) : ∃ n : N V, ipow (1 / 2 : R) n < ε := by
  obtain ⟨n, hn⟩ := exists_ncast_gt (V := V) ε⁻¹
  exact ⟨n, (inv_lt_inv₀ hε (ipow_half_pos n)).1 (hn.trans (ncast_lt_ipow n))⟩

end Blackwell
