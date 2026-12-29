import Blackwell.Reals
import Blackwell.Quotients
import Blackwell.FractionField

/-!
# Every model of ZF contains a complete ordered field

A complete ordered field is constructed from Cauchy sequences of rational numbers, inside the model.

1. The rational numbers of `V` are the fractions `(a - b) / (d + 1)`, where `a`, `b`, `d` are
   natural numbers of `V`. They form an ordered field `K` with internal operations. This field is
   archimedean with respect to the natural numbers of `V`.
2. The Cauchy sequences `N V → K` that are elements of `V` form a ring, and the sequences that
   converge to `0` form a maximal ideal. The quotient `R` is a field. It is ordered by `r < s` if
   the sequences are eventually separated by a positive constant. A real number is coded by the set
   of all Cauchy sequences that represent it.
3. Let `S` be an internal, nonempty and bounded property of real numbers. Let `x n` be the least
   fraction with denominator `n + 1` (above a fixed lower bound) that is an upper bound of `S`. The
   sequence `x` is defined from `S`, so it is an element of `V`. It is a Cauchy sequence, and its
   class is the least upper bound of `S`.

The axiom of choice in `V` is not used. In step 3 the terms of the sequence are defined uniquely, as
least elements, and no representatives of the elements of `S` are chosen. The natural numbers of `V`
may be nonstandard. All sequences are indexed by them, and induction and recursion are applied only
to properties and functions that are elements of `V`. Lean's own classical logic is used only to
reason about `V`; an object counts as an element of `V` only by a proof that it is `Internal`.
-/

universe u v v₁

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Filter

set_option linter.unusedSectionVars false

/-! ### The rational numbers -/

/-- `K` is an ordered field with internal operations, `cast` is an internal embedding of the
natural numbers of `V`, and `K` is archimedean with respect to it. -/
class IRat (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (K : Type v) [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [ICode V K] where
  /-- The embedding of the natural numbers of `V`. -/
  cast : N V →+* K
  add_internal : Internal V fun p : K × K => p.1 + p.2
  mul_internal : Internal V fun p : K × K => p.1 * p.2
  le_internal : Internal V fun p : K × K => p.1 ≤ p.2
  cast_internal : Internal V cast
  cast_nonneg : ∀ n, 0 ≤ cast n
  exists_ge : ∀ x, ∃ n, x ≤ cast n

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

variable (V) in
/-- The rational numbers of `V`. They are the fractions `(a - b) / (d + 1)`. A number is coded by
the set of all triples `(a, b, d)` that represent it. -/
theorem exists_irat : ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
    (_ : ICode V K), Nonempty (IRat V K) := by
  obtain ⟨K, _, _, _, f, hf, hK⟩ := exists_fractions (N V)
  have h₀ : ∀ n, 0 ≤ f n := fun n => (hK _).2 ⟨n, 1, one_ne_zero, by simp⟩
  have hle : ∀ a b, f a ≤ f b ↔ a ≤ b := by
    have : Monotone f := fun a b h => by
      obtain ⟨d, rfl⟩ := h
      rw [map_add]; exact le_add_of_nonneg_right (h₀ d)
    exact fun a b => (this.strictMono_of_injective hf).le_iff_le
  have hpos : ∀ d, 0 < f d + 1 := fun d => by linarith [h₀ d]
  obtain ⟨q, q_def⟩ : ∃ q : N V × N V × N V → K, ∀ p, q p = (f p.1 - f p.2.1) / (f p.2.2 + 1) :=
    ⟨_, fun _ => rfl⟩
  have hs : ∀ x, ∃ p, x = q p := fun x => by
    have key : ∀ x, 0 ≤ x → ∃ a d, x = f a / (f d + 1) := fun x hx => by
      obtain ⟨a, d, hd, rfl⟩ := (hK x).1 hx
      obtain ⟨e, rfl⟩ := (N.eq_zero_or_succ d).resolve_left hd
      exact ⟨a, e, by simp⟩
    rcases le_total 0 x with h | h
    · obtain ⟨a, d, rfl⟩ := key x h
      exact ⟨(a, 0, d), by simp [q_def]⟩
    · obtain ⟨a, d, h⟩ := key (-x) (by linarith)
      exact ⟨(0, a, d), by simp only [q_def, map_zero, zero_sub, neg_div, ← h, neg_neg]⟩
  have hq : ∀ p p', q p ≤ q p' ↔ p.1 * (p'.2.2 + 1) + p'.2.1 * (p.2.2 + 1) ≤
      p'.1 * (p.2.2 + 1) + p.2.1 * (p'.2.2 + 1) := fun p p' => by
    rw [q_def, q_def, div_le_div_iff₀ (hpos _) (hpos _), ← hle]
    simp only [map_add, map_mul, map_one]
    constructor <;> intro h <;> linarith
  obtain ⟨_, hE⟩ := exists_quotient_code (V := V) (fun p x => x = q p) hs
    (fun h h' => h.trans h'.symm) (by
      simp only [exists_eq_left]; simp only [le_antisymm_iff, hq]; internal)
  have hq' : Internal V q := .of_graph hE
  have hd : ∀ d d', f (d * d' + d + d') + 1 = (f d + 1) * (f d' + 1) := fun d d' => by
    simp only [map_add, map_mul]; ring
  have hop : ∀ (op : K → K → K) (t : N V × N V × N V → N V × N V × N V → N V × N V × N V),
      Internal V (fun p : (N V × N V × N V) × (N V × N V × N V) => t p.1 p.2) →
      (∀ p p', op (q p) (q p') = q (t p p')) → Internal V fun x : K × K => op x.1 x.2 := by
    intro op t ht h
    refine .of_graph' (fun x y => ∃ p p', x.1 = q p ∧ x.2 = q p' ∧ y = q (t p p')) (by internal) ?_
    rintro ⟨x, x'⟩ y
    obtain ⟨p, rfl⟩ := hs x
    obtain ⟨p', rfl⟩ := hs x'
    simp only [← h]
    exact ⟨fun ⟨_, _, h₁, h₂, h₃⟩ => by rw [h₃, h₁, h₂], fun h => ⟨p, p', rfl, rfl, h⟩⟩
  refine ⟨K, _, _, inferInstance, _, ⟨⟨f, ?_, ?_, ?_, ?_, h₀, fun x => ?_⟩⟩⟩
  · refine hop (· + ·) (fun p p' => (p.1 * (p'.2.2 + 1) + (p.2.2 + 1) * p'.1,
      p.2.1 * (p'.2.2 + 1) + (p.2.2 + 1) * p'.2.1, p.2.2 * p'.2.2 + p.2.2 + p'.2.2))
      (by internal) fun p p' => ?_
    simp only [q_def, div_add_div _ _ (hpos _).ne' (hpos _).ne', map_add, map_mul, map_one]
    ring
  · refine hop (· * ·) (fun p p' => (p.1 * p'.1 + p.2.1 * p'.2.1, p.1 * p'.2.1 + p.2.1 * p'.1,
      p.2.2 * p'.2.2 + p.2.2 + p'.2.2)) (by internal) fun p p' => ?_
    simp only [q_def, hd, div_mul_div_comm]
    simp only [map_add, map_mul]
    ring
  · have h : ∀ x : K × K, x.1 ≤ x.2 ↔ ∃ p p', x.1 = q p ∧ x.2 = q p' ∧
        p.1 * (p'.2.2 + 1) + p'.2.1 * (p.2.2 + 1) ≤
          p'.1 * (p.2.2 + 1) + p.2.1 * (p'.2.2 + 1) := by
      rintro ⟨x, x'⟩
      simp only [← hq]
      obtain ⟨p, rfl⟩ := hs x
      obtain ⟨p', rfl⟩ := hs x'
      exact ⟨fun h => ⟨p, p', rfl, rfl, h⟩, fun ⟨_, _, h₁, h₂, h₃⟩ => by rwa [h₁, h₂]⟩
    simp only [h]
    internal
  · have h : ∀ n, f n = q (n, 0, 0) := fun n => by simp [q_def]
    have h' : (f : N V → K) = fun n => q (n, 0, 0) := funext h
    rw [h']; internal
  · obtain ⟨p, rfl⟩ := hs x
    refine ⟨p.1, ?_⟩
    rw [q_def, div_le_iff₀ (hpos _)]
    nlinarith [h₀ p.1, h₀ p.2.1, h₀ p.2.2, mul_nonneg (h₀ p.1) (h₀ p.2.2)]

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [ICode V K]
  [IRat V K] {α : Type v₁} [ICode V α]

local notation "ν" => IRat.cast (V := V) (K := K)

section
variable {f g : α → K}

lemma Internal.kadd (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x + g x :=
  Internal.comp₂ (f := (· + ·)) IRat.add_internal hf hg

lemma Internal.kmul (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x * g x :=
  Internal.comp₂ (f := (· * ·)) IRat.mul_internal hf hg

lemma Internal.kle (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x ≤ g x :=
  Internal.comp₂ (f := (· ≤ ·)) IRat.le_internal hf hg

attribute [local internal] Internal.kadd Internal.kmul Internal.kle

lemma Internal.klt (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x < g x := by
  simp only [← not_le]; internal

lemma Internal.kneg (hf : Internal V f) : Internal V fun x => - f x := by
  refine .of_graph' (fun x y => f x + y = 0) (by internal) fun x y => ?_
  rw [add_comm]; exact eq_neg_iff_add_eq_zero.symm

attribute [local internal] Internal.klt Internal.kneg

lemma Internal.ksub (hf : Internal V f) (hg : Internal V g) : Internal V fun x => f x - g x := by
  simp only [sub_eq_add_neg]; internal

lemma Internal.kinv (hf : Internal V f) : Internal V fun x => (f x)⁻¹ := by
  refine .of_graph' (fun x y => (f x = 0 ∧ y = 0) ∨ f x * y = 1) (by internal) fun x y => ?_
  by_cases h : f x = 0
  · simp [h]
  · simp only [h, false_and, false_or]
    exact ⟨fun hy => (inv_eq_of_mul_eq_one_right hy).symm, fun hy => hy ▸ mul_inv_cancel₀ h⟩

lemma Internal.kabs (hf : Internal V f) : Internal V fun x => |f x| := by
  classical
  have : (fun x => |f x|) = fun x => if 0 ≤ f x then f x else - f x := by
    funext x
    split_ifs with h
    · exact abs_of_nonneg h
    · exact abs_of_neg (not_le.1 h)
  rw [this]; internal

lemma Internal.kcast {f : α → N V} (hf : Internal V f) : Internal V fun x => ν (f x) :=
  (IRat.cast_internal (V := V) (K := K)).comp hf

end

attribute [local internal] Internal.kadd Internal.kmul Internal.kle Internal.klt Internal.kneg
  Internal.ksub Internal.kinv Internal.kabs Internal.kcast

/-! ### Cauchy sequences -/

/-- `x` is a Cauchy sequence: for every `ε > 0` it is eventually within `ε` of a constant. -/
def IsCau (x : N V → K) : Prop := ∀ ε, 0 < ε → ∃ a, ∀ᶠ m in atTop, |x m - a| < ε

/-- `x` converges to `0`. -/
def IsNull (x : N V → K) : Prop := ∀ ε, 0 < ε → ∀ᶠ m in atTop, |x m| < ε

lemma Internal.isCau : Internal V fun x : IFun V (N V) K => IsCau x := by
  simp only [IsCau, eventually_atTop]; internal

lemma Internal.isNull {f : α → N V → K} (hf : Internal V fun p : α × N V => f p.1 p.2) :
    Internal V fun x => IsNull (f x) := by
  simp only [IsNull, eventually_atTop]; internal

lemma IsCau.const (a : K) : IsCau fun _ : N V => a := fun ε hε =>
  ⟨a, .of_forall fun _ => by simpa using hε⟩

lemma IsCau.neg {x : N V → K} (hx : IsCau x) : IsCau (-x) := fun ε hε => by
  obtain ⟨a, ha⟩ := hx ε hε
  refine ⟨-a, ha.mono fun m hm => ?_⟩
  rwa [Pi.neg_apply, neg_sub_neg, abs_sub_comm]

lemma IsCau.add {x y : N V → K} (hx : IsCau x) (hy : IsCau y) : IsCau (x + y) := fun ε hε => by
  obtain ⟨a, ha⟩ := hx (ε / 2) (by linarith)
  obtain ⟨b, hb⟩ := hy (ε / 2) (by linarith)
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with m h₁ h₂
  rw [Pi.add_apply, add_sub_add_comm]
  linarith [abs_add_le (x m - a) (y m - b)]

/-- A Cauchy sequence is eventually bounded. -/
lemma IsCau.bounded {x : N V → K} (hx : IsCau x) : ∃ B, 0 < B ∧ ∀ᶠ m in atTop, |x m| ≤ B := by
  obtain ⟨a, ha⟩ := hx 1 one_pos
  refine ⟨|a| + 1, by positivity, ha.mono fun m hm => ?_⟩
  linarith [abs_sub_abs_le_abs_sub (x m) a]

lemma IsCau.mul {x y : N V → K} (hx : IsCau x) (hy : IsCau y) : IsCau (x * y) := fun ε hε => by
  obtain ⟨B, hB, hB'⟩ := hx.bounded
  obtain ⟨D, hD, hD'⟩ := hy.bounded
  obtain ⟨a, ha⟩ := hx (ε / (2 * (D + 1))) (by positivity)
  obtain ⟨b, hb⟩ := hy (min 1 (ε / (2 * B))) (by positivity)
  refine ⟨a * b, ?_⟩
  filter_upwards [hB', hD', ha, hb] with m h₁ h₂ h₃ h₄
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at h₄
  rw [lt_div_iff₀ (by positivity)] at h₃
  have h₅ : |b| ≤ D + 1 := by linarith [abs_sub_abs_le_abs_sub b (y m), abs_sub_comm b (y m)]
  calc |(x * y) m - a * b| = |x m * (y m - b) + (x m - a) * b| := by
        rw [Pi.mul_apply]; congr 1; ring
    _ ≤ |x m| * |y m - b| + |x m - a| * |b| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ B * |y m - b| + |x m - a| * (D + 1) := by gcongr
    _ < ε := by linarith

/-- A Cauchy sequence that does not converge to `0` is eventually far from `0`, with constant
sign. -/
lemma IsCau.sign {x : N V → K} (hx : IsCau x) (h : ¬ IsNull x) :
    ∃ δ, 0 < δ ∧ ((∀ᶠ m in atTop, δ ≤ x m) ∨ ∀ᶠ m in atTop, x m ≤ -δ) := by
  simp only [IsNull, not_forall, not_eventually, not_lt] at h
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨a, ha⟩ := hx (ε / 4) (by linarith)
  obtain ⟨m, hm, hm'⟩ := (h.and_eventually ha).exists
  rw [abs_lt] at hm'
  refine ⟨ε / 2, by linarith, ?_⟩
  rcases le_abs.1 hm with h' | h'
  · refine .inl (ha.mono fun k hk => ?_)
    rw [abs_lt] at hk; linarith
  · refine .inr (ha.mono fun k hk => ?_)
    rw [abs_lt] at hk; linarith

lemma IsCau.inv {x : N V → K} (hx : IsCau x) (h : ¬ IsNull x) : IsCau x⁻¹ := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hx.sign h
  have h : ∀ᶠ m in atTop, δ ≤ |x m| :=
    h.elim (fun h => h.mono fun m hm => le_abs.2 (.inl hm))
      fun h => h.mono fun m hm => le_abs.2 (.inr (by linarith))
  obtain ⟨a, ha⟩ := hx (min (δ / 2) (ε * (δ * (δ / 2)))) (by positivity)
  refine ⟨a⁻¹, ?_⟩
  filter_upwards [h, ha] with m h₁ h₂
  rw [lt_min_iff] at h₂
  have h₃ : δ / 2 ≤ |a| := by linarith [abs_sub_abs_le_abs_sub (x m) a]
  have h₄ : x m ≠ 0 := abs_pos.1 (by linarith)
  have h₅ : a ≠ 0 := abs_pos.1 (by linarith)
  rw [Pi.inv_apply, inv_sub_inv h₄ h₅, abs_div, abs_mul, abs_sub_comm, div_lt_iff₀ (by positivity)]
  refine h₂.2.trans_le ?_
  gcongr

lemma IsCau.abs {x : N V → K} (hx : IsCau x) : IsCau fun m => |x m| := fun ε hε => by
  obtain ⟨a, ha⟩ := hx ε hε
  exact ⟨|a|, ha.mono fun m hm => (abs_abs_sub_abs_le (x m) a).trans_lt hm⟩

lemma IsNull.of_eventually {x : N V → K} (h : ∀ᶠ m in atTop, x m = 0) : IsNull x := fun ε hε =>
  h.mono fun m hm => by rwa [hm, abs_zero]

/-! ### The field of real numbers -/

variable (V K) in
/-- The ring of the Cauchy sequences that are elements of `V`. -/
def cauRing : Subring (N V → K) where
  carrier := {x | Internal V x ∧ IsCau x}
  one_mem' := ⟨.const _, .const 1⟩
  zero_mem' := ⟨.const _, .const 0⟩
  add_mem' hx hy := ⟨hx.1.kadd hy.1, hx.2.add hy.2⟩
  mul_mem' hx hy := ⟨hx.1.kmul hy.1, hx.2.mul hy.2⟩
  neg_mem' hx := ⟨hx.1.kneg, hx.2.neg⟩

variable (V K) in
/-- The ideal of the sequences that converge to `0`. -/
def nullIdeal : Ideal (cauRing V K) where
  carrier := {x | IsNull x.1}
  zero_mem' := .of_eventually (.of_forall fun _ => rfl)
  add_mem' {x y} hx hy := fun ε hε => by
    filter_upwards [hx (ε / 2) (by linarith), hy (ε / 2) (by linarith)] with m h₁ h₂
    change |x.1 m + y.1 m| < ε
    linarith [abs_add_le (x.1 m) (y.1 m)]
  smul_mem' a x hx := fun ε hε => by
    obtain ⟨B, hB, h⟩ := a.2.2.bounded
    filter_upwards [h, hx (ε / B) (by positivity)] with m h₁ h₂
    change |a.1 m * x.1 m| < ε
    rw [lt_div_iff₀ hB] at h₂
    rw [abs_mul]
    nlinarith [abs_nonneg (x.1 m)]

lemma mem_nullIdeal {x : cauRing V K} : x ∈ nullIdeal V K ↔ IsNull x.1 := Iff.rfl

instance nullIdeal_isMaximal : (nullIdeal V K).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · obtain ⟨m, hm⟩ := (h 1 one_pos).exists
    exact absurd hm (by simp)
  · let y : cauRing V K := ⟨x.1⁻¹, x.2.1.kinv, x.2.2.inv hx⟩
    have h : x * y - 1 ∈ nullIdeal V K := by
      obtain ⟨δ, hδ, h⟩ := x.2.2.sign hx
      have h : ∀ᶠ m in atTop, x.1 m ≠ 0 :=
        h.elim (fun h => h.mono fun m hm => (hδ.trans_le hm).ne')
          fun h => h.mono fun m hm => (hm.trans_lt (neg_neg_of_pos hδ)).ne
      refine .of_eventually (h.mono fun m hm => ?_)
      change x.1 m * (x.1 m)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ hm, sub_self]
    have := J.sub_mem (J.mul_mem_right y hxJ) (hJ h)
    rwa [sub_sub_cancel] at this

variable (V K) in
/-- The Cauchy sequences modulo the null sequences form an ordered field. One class is smaller than
another if the sequences are eventually separated by a positive constant. -/
theorem exists_completion : ∃ (R : Type (max u v)) (_ : Field R) (_ : LinearOrder R)
    (_ : IsStrictOrderedRing R) (q : cauRing V K →+* R), Function.Surjective q ∧
    (∀ x y, q x = q y ↔ IsNull (x.1 - y.1)) ∧
    ∀ x y, q x < q y ↔ ∃ δ, 0 < δ ∧ ∀ᶠ m in atTop, x.1 m + δ ≤ y.1 m := by
  let R := cauRing V K ⧸ nullIdeal V K
  let _ : Field R := Ideal.Quotient.field _
  let q : cauRing V K →+* R := Ideal.Quotient.mk _
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hq : ∀ x y, q x = q y ↔ IsNull (x.1 - y.1) := fun x y => Ideal.Quotient.eq
  have hq₀ : ∀ x, q x = 0 ↔ IsNull x.1 := fun x => Ideal.Quotient.eq_zero_iff_mem
  let A : cauRing V K → cauRing V K := fun x => ⟨fun m => |x.1 m|, x.2.1.kabs, x.2.2.abs⟩
  have hA : ∀ x, (∀ᶠ m in atTop, 0 ≤ x.1 m) → q (A x) = q x := fun x h => by
    refine (hq _ _).2 (.of_eventually (h.mono fun m hm => ?_))
    change |x.1 m| - x.1 m = 0
    rw [abs_of_nonneg hm, sub_self]
  -- the classes of the sequences without negative terms are the nonnegative elements
  let P : Subsemiring R :=
    { carrier := {r | ∃ x, (∀ m, 0 ≤ x.1 m) ∧ q x = r}
      one_mem' := ⟨1, fun _ => zero_le_one, map_one q⟩
      zero_mem' := ⟨0, fun _ => le_rfl, map_zero q⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, fun m => add_nonneg (hx m) (hy m), map_add q x y⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, fun m => mul_nonneg (hx m) (hy m), map_mul q x y⟩ }
  have hP : ∀ x, (∀ᶠ m in atTop, 0 ≤ x.1 m) → q x ∈ P := fun x h =>
    ⟨A x, fun m => abs_nonneg _, hA x h⟩
  have hP₁ : ∀ r ∈ P, -r ∈ P → r = 0 := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have h : IsNull (x + y).1 := (hq₀ _).1 (by rw [map_add, h, add_neg_cancel])
    refine (hq₀ x).2 fun ε hε => (h ε hε).mono fun m hm => ?_
    change |x.1 m + y.1 m| < ε at hm
    rw [abs_of_nonneg (hx m)]
    rw [abs_of_nonneg (add_nonneg (hx m) (hy m))] at hm
    linarith [hy m]
  have hP₂ : ∀ r, r ∈ P ∨ -r ∈ P := by
    intro r
    obtain ⟨x, rfl⟩ := hs r
    by_cases hx : IsNull x.1
    · rw [(hq₀ x).2 hx]; exact .inl P.zero_mem
    obtain ⟨δ, hδ, h | h⟩ := x.2.2.sign hx
    · exact .inl (hP x (h.mono fun m hm => hδ.le.trans hm))
    · refine .inr (map_neg q x ▸ hP (-x) (h.mono fun m hm => ?_))
      change 0 ≤ - x.1 m
      linarith
  obtain ⟨o, ho, hle⟩ := exists_order_of_cone P hP₁ hP₂
  refine ⟨R, _, o, ho, q, hs, hq, fun x y => ?_⟩
  rw [lt_iff_le_and_ne, hle, Ne, ← map_sub]
  constructor
  · rintro ⟨⟨z, hz, h⟩, hne⟩
    have hz' : ¬ IsNull z.1 := fun hn => hne (by
      rw [(hq₀ z).2 hn, map_sub, eq_comm, sub_eq_zero] at h; exact h.symm)
    obtain ⟨δ, hδ, h' | h'⟩ := z.2.2.sign hz'
    · refine ⟨δ / 2, by linarith, ?_⟩
      filter_upwards [h', (hq _ _).1 h (δ / 2) (by linarith)] with m h₁ h₂
      change |z.1 m - (y.1 m - x.1 m)| < _ at h₂
      rw [abs_lt] at h₂
      linarith
    · obtain ⟨m, hm⟩ := h'.exists
      linarith [hz m]
  · rintro ⟨δ, hδ, h⟩
    refine ⟨hP _ (h.mono fun m hm => ?_), fun he => ?_⟩
    · change 0 ≤ y.1 m - x.1 m
      linarith
    · obtain ⟨m, h₁, h₂⟩ := (h.and ((hq _ _).1 he δ hδ)).exists
      change |x.1 m - y.1 m| < δ at h₂
      rw [abs_lt] at h₂
      linarith

/-! ### Least upper bounds -/

/-- Let `U` be an internal property that holds above some point and fails somewhere. Let `x n` be
the least fraction with denominator `n + 1`, above a fixed lower bound, that has the property `U`.
Then `x` is an element of `V`, all its terms satisfy `U`, and `x n - 1 / (n + 1)` does not. -/
lemma exists_cut (U : K → Prop) (hU : Internal V U) (hup : ∀ a b, a ≤ b → U a → U b)
    (h₁ : ∃ a, U a) (h₂ : ∃ a, ¬ U a) :
    ∃ x : N V → K, Internal V x ∧ (∀ n, U (x n)) ∧ ∀ n, ¬ U (x n - (ν (n + 1))⁻¹) := by
  obtain ⟨a₁, h₁⟩ := h₁
  obtain ⟨a₂, h₂⟩ := h₂
  obtain ⟨n₁, hn₁⟩ := IRat.exists_ge (V := V) a₁
  obtain ⟨n₂, hn₂⟩ := IRat.exists_ge (V := V) (-a₂)
  have hpos : ∀ n, 0 < ν (n + 1) := fun n => by
    rw [map_add, map_one]; linarith [IRat.cast_nonneg (K := K) n]
  let Q : N V → N V → Prop := fun n k => U (ν k * (ν (n + 1))⁻¹ - ν n₂)
  have hQ : Internal V fun p : N V × N V => Q p.1 p.2 := by simp only [Q]; internal
  have hex : ∀ n, ∃ k, Q n k := fun n => ⟨(n₁ + n₂) * (n + 1), hup a₁ _ (by
    rwa [map_mul, mul_assoc, mul_inv_cancel₀ (hpos n).ne', mul_one, map_add, add_sub_cancel_right])
    h₁⟩
  have hl := fun n => N.least_spec (hQ.right n) (hex n)
  refine ⟨fun n => ν (N.least (Q n)) * (ν (n + 1))⁻¹ - ν n₂, by internal, fun n => (hl n).1,
    fun n h => ?_⟩
  beta_reduce at h
  rcases N.eq_zero_or_succ (N.least (Q n)) with h' | ⟨k, h'⟩
  · refine h₂ (hup _ _ ?_ h)
    rw [h', map_zero, zero_mul]
    linarith [inv_pos.2 (hpos n)]
  · refine (hl n).2 k (h' ▸ N.lt_add_one' k) ?_
    have : ν k * (ν (n + 1))⁻¹ - ν n₂ =
        ν (N.least (Q n)) * (ν (n + 1))⁻¹ - ν n₂ - (ν (n + 1))⁻¹ := by
      rw [h', map_add ν k 1, map_one]; ring
    change U _
    rwa [this]

/-- The numbers `1 / (n + 1)` converge to `0`. -/
lemma eventually_inv_lt {ε : K} (hε : 0 < ε) : ∃ n, ∀ m, n ≤ m → (ν (m + 1))⁻¹ < ε := by
  obtain ⟨n, hn⟩ := IRat.exists_ge (V := V) ε⁻¹
  refine ⟨n, fun m hm => inv_lt_of_inv_lt₀ hε ?_⟩
  obtain ⟨d, rfl⟩ := hm
  rw [map_add, map_add, map_one]
  linarith [IRat.cast_nonneg (K := K) d]

/-- Every model `V` of ZF contains a complete ordered field. -/
theorem exists_ireal (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R) (_ : ICode V R),
      IReal V R := by
  obtain ⟨K, _, _, _, _, ⟨_⟩⟩ := exists_irat V
  obtain ⟨R, _, _, _, q, hs, hq, hlt⟩ := exists_completion V K
  -- the sequence `F` represents the real number `r`
  obtain ⟨E, E_def⟩ : ∃ E : IFun V (N V) K → R → Prop, ∀ F r, E F r ↔
      ∃ h : IsCau F, q ⟨F, F.internal, h⟩ = r := ⟨_, fun _ _ => Iff.rfl⟩
  have hEq : ∀ x : cauRing V K, E ⟨x.1, x.2.1⟩ (q x) := fun x => (E_def _ _).2 ⟨x.2.2, rfl⟩
  have hE₁ : ∀ r, ∃ F, E F r := fun r => by
    obtain ⟨x, rfl⟩ := hs r
    exact ⟨_, hEq x⟩
  have hE₂ : ∀ {F r}, E F r → ∃ x : cauRing V K, (∀ m, F m = x.1 m) ∧ r = q x := fun {F r} h => by
    obtain ⟨h, rfl⟩ := (E_def _ _).1 h
    exact ⟨_, fun _ => rfl, rfl⟩
  have hE₃ : ∀ F G, (∃ r, E F r ∧ E G r) ↔ IsCau F ∧ IsCau G ∧ IsNull fun m => F m - G m := by
    simp only [E_def]
    intro F G
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, h', e⟩
      exact ⟨h, h', (hq _ _).1 e.symm⟩
    · rintro ⟨h, h', e⟩
      exact ⟨_, ⟨h, rfl⟩, h', ((hq _ _).2 e).symm⟩
  obtain ⟨_, hE⟩ := exists_quotient_code (V := V) E hE₁
    (fun h h' => by
      obtain ⟨_, rfl⟩ := (E_def _ _).1 h
      obtain ⟨_, rfl⟩ := (E_def _ _).1 h'
      rfl)
    (by
      have h := Internal.isCau (V := V) (K := K)
      simp only [hE₃]
      exact (h.comp .fst').and ((h.comp .snd').and (Internal.isNull (by internal))))
  have hop : ∀ (op : R → R → R) (t : K → K → K) (t' : cauRing V K → cauRing V K → cauRing V K),
      Internal V (fun p : K × K => t p.1 p.2) → (∀ x y m, (t' x y).1 m = t (x.1 m) (y.1 m)) →
      (∀ x y, op (q x) (q y) = q (t' x y)) → Internal V fun x : R × R => op x.1 x.2 := by
    intro op t t' ht h₁ h₂
    refine .of_graph' (fun x r => ∃ F G H, E F x.1 ∧ E G x.2 ∧ E H r ∧ ∀ m, H m = t (F m) (G m))
      (by internal) ?_
    rintro ⟨x, y⟩ r
    constructor
    · rintro ⟨F, G, H, hF, hG, hH, h⟩
      obtain ⟨a, ha, rfl⟩ := hE₂ hF
      obtain ⟨b, hb, rfl⟩ := hE₂ hG
      obtain ⟨d, hd, rfl⟩ := hE₂ hH
      rw [h₂]
      refine congrArg q (Subtype.ext (funext fun m => ?_))
      rw [h₁, ← hd, h, ha, hb]
    · rintro rfl
      obtain ⟨a, rfl⟩ := hs x
      obtain ⟨b, rfl⟩ := hs y
      simp only [h₂]
      exact ⟨_, _, _, hEq a, hEq b, hEq _, h₁ a b⟩
  have hlt' : ∀ r s : R, r < s ↔ ∃ F G, E F r ∧ E G s ∧
      ∃ δ, 0 < δ ∧ ∃ n, ∀ m, n ≤ m → F m + δ ≤ G m := by
    intro r s
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := hs r
      obtain ⟨b, rfl⟩ := hs s
      obtain ⟨δ, hδ, h⟩ := (hlt a b).1 h
      exact ⟨_, _, hEq a, hEq b, δ, hδ, eventually_atTop.1 h⟩
    · rintro ⟨F, G, hF, hG, δ, hδ, h⟩
      obtain ⟨a, ha, rfl⟩ := hE₂ hF
      obtain ⟨b, hb, rfl⟩ := hE₂ hG
      simp only [ha, hb] at h
      exact (hlt a b).2 ⟨δ, hδ, eventually_atTop.2 h⟩
  have hle : Internal V fun p : R × R => p.1 ≤ p.2 := by
    simp only [← not_lt, hlt']; internal
  refine ⟨R, _, _, inferInstance, inferInstance, ⟨?_, ?_, hle, fun S hS h₁ h₂ => ?_⟩⟩
  · exact hop (· + ·) (· + ·) (· + ·) IRat.add_internal (fun _ _ _ => rfl)
      fun x y => (map_add q x y).symm
  · exact hop (· * ·) (· * ·) (· * ·) IRat.mul_internal (fun _ _ _ => rfl)
      fun x y => (map_mul q x y).symm
  -- the class of a constant sequence
  let k : K → cauRing V K := fun a => ⟨fun _ => a, .const a, .const a⟩
  have hk : Internal V fun a => q (k a) := by
    refine .of_graph' (fun a r => E ⟨fun _ => a, .const a⟩ r) (by internal) fun a r => ?_
    refine ⟨fun h => ?_, fun h => h ▸ hEq (k a)⟩
    obtain ⟨x, hx, rfl⟩ := hE₂ h
    exact congrArg q (Subtype.ext (funext fun m => (hx m).symm))
  have hkm : ∀ a b, a ≤ b → q (k a) ≤ q (k b) := fun a b hab => by
    refine not_lt.1 fun h => ?_
    obtain ⟨δ, hδ, h⟩ := (hlt _ _).1 h
    obtain ⟨m, hm⟩ := h.exists
    change b + δ ≤ a at hm
    linarith
  have hkl : ∀ r, ∃ a, r ≤ q (k a) := fun r => by
    obtain ⟨x, rfl⟩ := hs r
    obtain ⟨B, -, hB⟩ := x.2.2.bounded
    refine ⟨B, not_lt.1 fun h => ?_⟩
    obtain ⟨δ, hδ, h⟩ := (hlt _ _).1 h
    obtain ⟨m, hm, hm'⟩ := (h.and hB).exists
    change B + δ ≤ x.1 m at hm
    linarith [le_abs_self (x.1 m)]
  have hkg : ∀ r, ∃ a, q (k a) < r := fun r => by
    obtain ⟨x, rfl⟩ := hs r
    obtain ⟨B, -, hB⟩ := x.2.2.bounded
    refine ⟨-B - 1, (hlt _ _).2 ⟨1, one_pos, hB.mono fun m hm => ?_⟩⟩
    change -B - 1 + 1 ≤ x.1 m
    linarith [neg_abs_le (x.1 m)]
  -- the approximations of the least upper bound
  obtain ⟨x, hx, hxU, hxL⟩ := exists_cut (V := V) (fun a => ∀ r, S r → r ≤ q (k a))
    (Internal.forall (P := fun a r => S r → r ≤ q (k a))
      ((hS.comp .snd').imp (.comp₂ (f := (· ≤ ·)) hle .snd' (hk.comp .fst'))))
    (fun a b hab h r hr => (h r hr).trans (hkm a b hab))
    (by
      obtain ⟨b, hb⟩ := h₂
      obtain ⟨a, ha⟩ := hkl b
      exact ⟨a, fun r hr => (hb r hr).trans ha⟩)
    (by
      obtain ⟨r, hr⟩ := h₁
      obtain ⟨a, ha⟩ := hkg r
      exact ⟨a, fun h => absurd (h r hr) (not_le.2 ha)⟩)
  have hxx : ∀ n m, x n - (IRat.cast (V := V) (n + 1))⁻¹ < x m := fun n m => not_le.1 fun h =>
    hxL n fun r hr => (hxU m r hr).trans (hkm _ _ h)
  have hxc : IsCau x := fun ε hε => by
    obtain ⟨n, hn⟩ := eventually_inv_lt (V := V) hε
    refine ⟨x n, eventually_atTop.2 ⟨n, fun m hm => ?_⟩⟩
    rw [abs_lt]
    constructor <;> linarith [hxx n m, hxx m n, hn n le_rfl, hn m hm]
  refine ⟨q ⟨x, hx, hxc⟩, fun r hr => ?_, fun b hb => ?_⟩
  · refine not_lt.1 fun h => ?_
    obtain ⟨y, rfl⟩ := hs r
    obtain ⟨δ, hδ, h⟩ := (hlt _ _).1 h
    obtain ⟨n, hn⟩ := eventually_inv_lt (V := V) hδ
    refine absurd (hxU n _ hr) (not_le.2 ((hlt _ _).2 ⟨δ - (IRat.cast (V := V) (n + 1))⁻¹,
      by linarith [hn n le_rfl], h.mono fun m hm => ?_⟩))
    change x n + _ ≤ y.1 m
    change x m + δ ≤ y.1 m at hm
    linarith [hxx n m]
  · refine not_lt.1 fun h => ?_
    obtain ⟨y, rfl⟩ := hs b
    obtain ⟨δ, hδ, h⟩ := (hlt _ _).1 h
    have hδ' : 0 < δ / 3 := by linarith
    obtain ⟨n, hn⟩ := eventually_inv_lt (V := V) hδ'
    refine hxL n fun r hr => (hb hr).trans ((hlt _ _).2 ⟨δ / 3, hδ', ?_⟩).le
    filter_upwards [h, eventually_ge_atTop n] with m hm hnm
    change y.1 m + δ / 3 ≤ x n - _
    change y.1 m + δ ≤ x m at hm
    linarith [hxx m n, hn n le_rfl, hn m hnm]

end Blackwell
