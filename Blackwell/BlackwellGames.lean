import Blackwell.Internal

/-!
# Binary Blackwell games inside a structure

In a binary Blackwell game two players choose bits simultaneously, in rounds `0, 1, 2, …`, and each
of them sees all earlier pairs of bits. Strategies assign probabilities to the two bits at each
finite history. Games of this kind were introduced by D. Blackwell, *Infinite G_δ-games with
imperfect information*. A winning set `E` need not be measurable, so the value of the game is
defined with inner and outer probabilities.

Inner probabilities are defined with closed subsets, and probabilities of closed sets with finite
sums, so that no measure is needed and the definitions make sense in ZF. D. A. Martin, *The
determinacy of Blackwell games*, and M. Vervoort, *Blackwell games*, use Borel measures instead. A
comparison with their definition is not formalized here.

As in `Blackwell.Internal`, all quantifiers range over the elements of `M`: real numbers, finite
sums, strategies, closed sets and winning sets are objects of `M`, and natural numbers are elements
of the `ω` of `M`, which may be nonstandard.

The real numbers are any complete ordered field of `M`. Completeness is asserted for all sets of
`M`, and not for subsets in the sense of Lean.
-/

open FirstOrder Language

universe u

namespace Blackwell

variable {M : Type u} [setLang.Structure M]

/-! ### Complete ordered fields -/

/-- A set `R` with two operations, a relation and two elements. Used with `α = M`, and in
`Blackwell.Sentences` with a type of variables. -/
structure FieldData (α : Type*) where
  /-- The underlying set. -/
  R : α
  /-- Addition, a function `R × R → R`. -/
  add : α
  /-- Multiplication, a function `R × R → R`. -/
  mul : α
  /-- The order, a set of ordered pairs. Only pairs of elements of `R` matter. -/
  le : α
  /-- The number `0`. -/
  zero : α
  /-- The number `1`. -/
  one : α

/-- `o` is a function from `X × X` to `X`. -/
def IsOp (o X : M) : Prop := ∃ P, IsProd P X X ∧ IsFunc o P X

/-- `X` with the operation `o` and the element `e` is a commutative monoid. -/
def IsCommMonoid (X o e : M) : Prop :=
  IsOp o X ∧ e ε X ∧
  (∀ x y z, x ε X → y ε X → App₂ o x y z → App₂ o y x z) ∧
  (∀ x y z a b c, x ε X → y ε X → z ε X →
    App₂ o x y a → App₂ o a z c → App₂ o y z b → App₂ o x b c) ∧
  (∀ x, x ε X → App₂ o x e x)

/-- `r` is the least upper bound of the set `B` of numbers. -/
def IsLub (K : FieldData M) (B r : M) : Prop :=
  r ε K.R ∧ (∀ x, x ε B → App K.le x r) ∧
  ∀ b, b ε K.R → (∀ x, x ε B → App K.le x b) → App K.le r b

/-- `r` is the greatest lower bound of the set `B` of numbers. -/
def IsGlb (K : FieldData M) (B r : M) : Prop :=
  r ε K.R ∧ (∀ x, x ε B → App K.le r x) ∧
  ∀ b, b ε K.R → (∀ x, x ε B → App K.le b x) → App K.le b r

/-- The axioms of a field. -/
def IsField (K : FieldData M) : Prop :=
  IsCommMonoid K.R K.add K.zero ∧ IsCommMonoid K.R K.mul K.one ∧ K.zero ≠ K.one ∧
  (∀ x, x ε K.R → ∃ y, y ε K.R ∧ App₂ K.add x y K.zero) ∧
  (∀ x, x ε K.R → x ≠ K.zero → ∃ y, y ε K.R ∧ App₂ K.mul x y K.one) ∧
  ∀ x y z s a b c, x ε K.R → y ε K.R → z ε K.R →
    App₂ K.add y z s → App₂ K.mul x s c → App₂ K.mul x y a → App₂ K.mul x z b → App₂ K.add a b c

/-- The order is total and compatible with the operations. -/
def IsFieldOrder (K : FieldData M) : Prop :=
  (∀ x y, x ε K.R → y ε K.R → App K.le x y ∨ App K.le y x) ∧
  (∀ x y, x ε K.R → y ε K.R → App K.le x y → App K.le y x → x = y) ∧
  (∀ x y z, x ε K.R → y ε K.R → z ε K.R → App K.le x y → App K.le y z → App K.le x z) ∧
  (∀ x y z a b, x ε K.R → y ε K.R → z ε K.R →
    App K.le x y → App₂ K.add x z a → App₂ K.add y z b → App K.le a b) ∧
  (∀ x y a, x ε K.R → y ε K.R →
    App K.le K.zero x → App K.le K.zero y → App₂ K.mul x y a → App K.le K.zero a)

/-- `K` is a complete ordered field: every nonempty set of numbers with an upper bound has a least
upper bound. -/
def IsRealField (K : FieldData M) : Prop :=
  IsField K ∧ IsFieldOrder K ∧
  ∀ B, Sub B K.R → (∃ x, x ε B) → (∃ b, b ε K.R ∧ ∀ x, x ε B → App K.le x b) → ∃ r, IsLub K B r

/-! ### Strategies -/

/-- `Z = 2 × 2`, the set of moves of one round. In `⟨a, b⟩`, player I chooses `a` and II
chooses `b`. -/
def IsMoves (Z : M) : Prop := ∃ t, IsTwo t ∧ IsProd Z t t

/-- `p` is a probability distribution on `2`: a function from `2` to `[0, 1]` such that
`p(0) + p(1) = 1`. -/
def IsDist (K : FieldData M) (p : M) : Prop :=
  ∃ t z o x y, IsEmp z ∧ IsSucc o z ∧ IsUPair t z o ∧ IsFunc p t K.R ∧
    App p z x ∧ App p o y ∧ App₂ K.add x y K.one ∧
    App K.le K.zero x ∧ App K.le x K.one ∧ App K.le K.zero y ∧ App K.le y K.one

/-- `α` is a behavioral strategy: a function that assigns a probability distribution on `2` to
each finite sequence of elements of `Z`. -/
def IsBehavioral (K : FieldData M) (Z α : M) : Prop :=
  ∃ S D, IsFinSeqs S Z ∧ (∀ p, p ε D ↔ IsDist K p) ∧ IsFunc α S D

/-- `α(h)(a) = x` -/
def BitProb (α h a x : M) : Prop := ∃ p, App α h p ∧ App p a x

/-- `w` is the weight function of the pair `(α, β)`: it is defined on the finite sequences of
elements of `Z`, with `w(∅) = 1` and `w(h ⌢ ⟨a, b⟩) = w(h) · α(h)(a) · β(h)(b)`. The number `w(h)`
is the probability that the play extends `h`. -/
def IsPairWeight (K : FieldData M) (Z α β w : M) : Prop :=
  ∃ S, IsFinSeqs S Z ∧ IsFunc w S K.R ∧ (∀ e, IsEmp e → App w e K.one) ∧
    ∀ h c h' a b x y u v q, h ε S → c ε Z → IsOPair c a b → IsSnoc h' h c →
      BitProb α h a x → BitProb β h b y → App w h u →
      App₂ K.mul u x q → App₂ K.mul q y v → App w h' v

/-! ### Weights of closed sets -/

/-- `r = ∑ d ∈ D, f(d)`, for a finite set `D`. For some natural number `n` there are a bijection
`e` from `n = {0, …, n - 1}` onto `D` and partial sums `s(0) = 0`, `s(i + 1) = s(i) + f(e(i))` with
`s(n) = r`. -/
def IsFinSum (K : FieldData M) (f D r : M) : Prop :=
  ∃ w n n' e s, IsOmega w ∧ n ε w ∧ IsSucc n' n ∧ IsBij e n D ∧ IsFunc s n' K.R ∧
    (∃ z, IsEmp z ∧ App s z K.zero) ∧
    (∀ i, i ε n → ∃ i' d a b c, IsSucc i' i ∧ App e i d ∧ App f d a ∧ App s i b ∧
      App₂ K.add b a c ∧ App s i' c) ∧
    App s n r

/-- `F` is a closed subset of `Z^ω`: each `x ∈ Z^ω` outside `F` has an initial segment `s` such
that no member of `F` extends `s`. -/
def IsClosedSet (Z F : M) : Prop :=
  (∀ x, x ε F → IsPlay x Z) ∧
  ∀ x, IsPlay x Z → ¬ x ε F →
    ∃ w n s, IsOmega w ∧ n ε w ∧ IsRestr s x n ∧ ∀ y, y ε F → ¬ IsRestr s y n

/-- `D` is the set of initial segments of length `m` of the members of `F`. -/
def IsLevel (F m D : M) : Prop := ∀ s, s ε D ↔ ∃ x, x ε F ∧ IsRestr s x m

/-- `r` is the weight of the closed set `F`. For each `m`, add the weights `w(s)` of the initial
segments `s` of length `m` of members of `F`; then `r` is the infimum of these sums. -/
def IsClosedWeight (K : FieldData M) (w F r : M) : Prop :=
  ∃ B, (∀ x, x ε B ↔ ∃ v m D, IsOmega v ∧ m ε v ∧ IsLevel F m D ∧ IsFinSum K w D x) ∧ IsGlb K B r

/-- `r` is the inner weight of `A ⊆ Z^ω`, the supremum of the weights of its closed subsets. -/
def IsInnerWeight (K : FieldData M) (Z w A r : M) : Prop :=
  ∃ B, (∀ x, x ε B ↔ ∃ F, Sub F A ∧ IsClosedSet Z F ∧ IsClosedWeight K w F x) ∧ IsLub K B r

/-- `r` is the outer weight of `A ⊆ Z^ω`, one minus the inner weight of the complement. -/
def IsOuterWeight (K : FieldData M) (Z w A r : M) : Prop :=
  ∃ C x, (∀ p, p ε C ↔ IsPlay p Z ∧ ¬ p ε A) ∧ IsInnerWeight K Z w C x ∧ r ε K.R ∧
    App₂ K.add r x K.one

/-! ### Values and determinacy -/

/-- `r` is the inner weight of `E` when I plays `α` and II plays `β`. -/
def IsInnerProb (K : FieldData M) (Z α β E r : M) : Prop :=
  ∃ w, IsPairWeight K Z α β w ∧ IsInnerWeight K Z w E r

/-- `r` is the outer weight of `E` when I plays `α` and II plays `β`. -/
def IsOuterProb (K : FieldData M) (Z α β E r : M) : Prop :=
  ∃ w, IsPairWeight K Z α β w ∧ IsOuterWeight K Z w E r

/-- `v` is the lower value: the supremum over I's strategies `α` of the infimum over II's
strategies `β` of the inner weight of `E`. -/
def IsLowerValue (K : FieldData M) (Z E v : M) : Prop :=
  ∃ A, (∀ a, a ε A ↔ ∃ α, IsBehavioral K Z α ∧
      ∃ B, (∀ x, x ε B ↔ ∃ β, IsBehavioral K Z β ∧ IsInnerProb K Z α β E x) ∧ IsGlb K B a) ∧
    IsLub K A v

/-- `v` is the upper value: the infimum over II's strategies `β` of the supremum over I's
strategies `α` of the outer weight of `E`. -/
def IsUpperValue (K : FieldData M) (Z E v : M) : Prop :=
  ∃ A, (∀ a, a ε A ↔ ∃ β, IsBehavioral K Z β ∧
      ∃ B, (∀ x, x ε B ↔ ∃ α, IsBehavioral K Z α ∧ IsOuterProb K Z α β E x) ∧ IsLub K B a) ∧
    IsGlb K A v

/-- Every binary Blackwell game has a value, computed in the field `K`: for every set
`E ⊆ (2 × 2)^ω`, the lower value and the upper value are the same number. -/
def BlackwellIn (K : FieldData M) : Prop :=
  ∀ Z E, IsMoves Z → (∀ p, p ε E → IsPlay p Z) →
    ∃ v, IsLowerValue K Z E v ∧ IsUpperValue K Z E v

end Blackwell
