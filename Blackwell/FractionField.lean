import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Order.Ring.Cone

/-!
# The ordered field of fractions of an ordered semiring

Let `S` be a linearly ordered commutative semiring in which `a ≤ b` holds if and only if `b = a + d`
for some `d`, as in the natural numbers. This file constructs a linearly ordered field `K` with an
embedding `f : S → K` such that every nonnegative element of `K` is a fraction `f a / f d`.

First, differences `a - b` are pairs `(a, b)` modulo the relation `a + b' = a' + b`. The pairs are
multiplied like numbers `a + b ω` with `ω² = 1`, so that `ω` takes the part of `-1`. The quotient is
an integral domain, and `K` is its field of fractions. An element of `K` is nonnegative if it is a
fraction of two elements of `S`.

The file is purely algebraic and does not mention models of set theory. For the natural numbers of a
model of ZF, `Blackwell/RealField.lean` proves that `K` is coded in the model. Representatives of
fractions are not chosen: a fraction is coded by the set of all triples that represent it.
-/

universe u

namespace Blackwell

open QuadraticAlgebra

/-- The order on a commutative ring with a given subsemiring of nonnegative elements. -/
theorem exists_order_of_cone {R : Type*} [CommRing R] [IsDomain R] (P : Subsemiring R)
    (h₁ : ∀ x ∈ P, -x ∈ P → x = 0) (h₂ : ∀ x, x ∈ P ∨ -x ∈ P) :
    ∃ (_ : LinearOrder R) (_ : IsStrictOrderedRing R), ∀ x y : R, x ≤ y ↔ y - x ∈ P := by
  classical
  have hP : P.toAddSubmonoid.IsPointed := h₁
  let o : LinearOrder R := LinearOrder.ofAddSubmonoid hP h₂
  have : IsOrderedRing R := IsOrderedRing.ofSubsemiring (S := P) hP
  exact ⟨o, IsOrderedRing.toIsStrictOrderedRing R, fun x y => Iff.rfl⟩

variable (S : Type u) [CommSemiring S] [LinearOrder S] [IsStrictOrderedRing S]
  [CanonicallyOrderedAdd S]

/-- `(a, b)` and `(a', b')` have the same difference if `a + b' = a' + b`. -/
def diffCon : RingCon (QuadraticAlgebra S 1 0) where
  r x y := x.re + y.im = y.re + x.im
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => by linear_combination h₁ + h₂⟩
  add' h₁ h₂ := by
    simp only [re_add, im_add]
    linear_combination h₁ + h₂
  mul' {w x y z} h₁ h₂ := by
    simp only [re_mul, im_mul]
    linear_combination y.re * h₁ - y.im * h₁ + x.re * h₂ - x.im * h₂

/-- The ring of differences: every element is `n` or `-n` for some `n` in `S`. -/
theorem exists_differences : ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (i : S →+* D),
    Function.Injective i ∧ ∀ z, ∃ n, z = i n ∨ z = - i n := by
  let D := (diffCon S).Quotient
  let q : QuadraticAlgebra S 1 0 →+* D := (diffCon S).mk'
  have hq : ∀ x y, q x = q y ↔ x.re + y.im = y.re + x.im := fun x y => (diffCon S).eq
  have hs : Function.Surjective q := (diffCon S).mk'_surjective
  let : Neg D := ⟨fun x => q ⟨0, 1⟩ * x⟩
  let : CommRing D :=
    { (inferInstance : CommSemiring D) with
      zsmul := zsmulRec
      neg_add_cancel := fun x => by
        obtain ⟨x, rfl⟩ := hs x
        change q _ * q x + q x = 0
        rw [← map_mul, ← map_add, ← map_zero q, hq]
        simp [add_comm] }
  have hneg : ∀ x, - q x = q ⟨x.im, x.re⟩ := fun x => by
    change q _ * q x = _
    rw [← map_mul, hq]; simp [add_comm]
  let i : S →+* D := q.comp (algebraMap S _)
  have hi : ∀ a b, i a = i b ↔ a = b := fun a b => by
    change q _ = q _ ↔ _
    rw [hq]; simp
  have hn : ∀ z, ∃ n, z = i n ∨ z = - i n := fun z => by
    obtain ⟨x, rfl⟩ := hs z
    rcases le_total x.re x.im with h | h
    · obtain ⟨n, hn⟩ := exists_add_of_le h
      refine ⟨n, .inr ?_⟩
      change _ = - q _
      rw [hneg, hq]; simp [hn, add_comm]
    · obtain ⟨n, hn⟩ := exists_add_of_le h
      refine ⟨n, .inl ?_⟩
      change _ = q _
      rw [hq]; simp [hn, add_comm]
  have : Nontrivial D := ⟨i 0, i 1, by simp only [ne_eq, hi, zero_ne_one, not_false_eq_true]⟩
  have : NoZeroDivisors D := ⟨fun {x y} h => by
    obtain ⟨m, hm⟩ := hn x
    obtain ⟨n, hn⟩ := hn y
    have h' : i (m * n) = i 0 := by
      rw [map_mul, map_zero]
      rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simpa using h
    rcases mul_eq_zero.1 ((hi _ _).1 h') with rfl | rfl
    · left; simpa using hm
    · right; simpa using hn⟩
  exact ⟨D, inferInstance, NoZeroDivisors.to_isDomain D, i, fun a b => (hi a b).1, hn⟩

/-- The ordered field of fractions: the nonnegative elements are the fractions `f a / f d`. -/
theorem exists_fractions : ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K)
    (_ : IsStrictOrderedRing K) (f : S →+* K),
    Function.Injective f ∧ ∀ x, 0 ≤ x ↔ ∃ a d, d ≠ 0 ∧ x = f a / f d := by
  obtain ⟨D, _, _, i, hi, hn⟩ := exists_differences S
  let K := FractionRing D
  let f : S →+* K := (algebraMap D K).comp i
  have hf : Function.Injective f := (IsFractionRing.injective D K).comp hi
  have hf₀ : ∀ {d}, d ≠ 0 → f d ≠ 0 := fun h => (map_ne_zero_iff f hf).2 h
  let P : Subsemiring K :=
    { carrier := {x | ∃ a d, d ≠ 0 ∧ x = f a / f d}
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, d, hd, rfl⟩ ⟨a', d', hd', rfl⟩
        refine ⟨a * d' + d * a', d * d', mul_ne_zero hd hd', ?_⟩
        rw [div_add_div _ _ (hf₀ hd) (hf₀ hd')]; simp
      mul_mem' := by
        rintro _ _ ⟨a, d, hd, rfl⟩ ⟨a', d', hd', rfl⟩
        exact ⟨a * a', d * d', mul_ne_zero hd hd', by rw [div_mul_div_comm]; simp⟩ }
  have hP₁ : ∀ x ∈ P, -x ∈ P → x = 0 := by
    rintro _ ⟨a, d, hd, rfl⟩ ⟨a', d', hd', h⟩
    have h₁ : f (a * d' + d * a') = f 0 := by
      have := div_add_div (f a) (f a') (hf₀ hd) (hf₀ hd')
      rw [← h, add_neg_cancel, eq_comm, div_eq_zero_iff] at this
      simpa [hf₀ hd, hf₀ hd'] using this
    have h₂ := (add_eq_zero.1 (hf h₁)).1
    simp [(mul_eq_zero.1 h₂).resolve_right hd']
  have hP₂ : ∀ x, x ∈ P ∨ -x ∈ P := by
    intro x
    obtain ⟨y, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    have hz₀ : z ≠ 0 := nonZeroDivisors.ne_zero hz
    obtain ⟨a, ha⟩ := hn y
    obtain ⟨d, hd⟩ := hn z
    have hd₀ : d ≠ 0 := by rintro rfl; exact hz₀ (by simpa using hd)
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
    · exact .inl ⟨a, d, hd₀, rfl⟩
    · exact .inr ⟨a, d, hd₀, by simp [f, div_neg]⟩
    · exact .inr ⟨a, d, hd₀, by simp [f, neg_div]⟩
    · exact .inl ⟨a, d, hd₀, by simp [f]⟩
  obtain ⟨o, ho, h⟩ := exists_order_of_cone P hP₁ hP₂
  exact ⟨K, inferInstance, o, ho, f, hf, fun x => by rw [h, sub_zero]; rfl⟩

end Blackwell
