import Blackwell.Language

/-!
# Set-theoretic notions inside a structure

`M` is any structure with one binary relation `ε`. Every quantifier below ranges over elements
of `M`, so "set", "function", "real" and "strategy" always mean an object of `M`. In particular
Lean's own choice principle does not provide any of these objects.
-/

open FirstOrder Language

universe u

namespace Blackwell

variable {M : Type u} [setLang.Structure M]

/-! ### Basic notions -/

/-- `a ⊆ b` -/
def Sub (a b : M) : Prop := ∀ x, x ε a → x ε b

/-- `e = ∅` -/
def IsEmp (e : M) : Prop := ∀ x, ¬ x ε e

/-- `s = n ∪ {n}` -/
def IsSucc (s n : M) : Prop := ∀ x, x ε s ↔ x ε n ∨ x = n

/-- `u = {a, b}` -/
def IsUPair (u a b : M) : Prop := ∀ x, x ε u ↔ x = a ∨ x = b

/-- `p = ⟨a, b⟩ = {{a}, {a, b}}` -/
def IsOPair (p a b : M) : Prop := ∃ s t, IsUPair s a a ∧ IsUPair t a b ∧ IsUPair p s t

/-- `P = X × Y` -/
def IsProd (P X Y : M) : Prop := ∀ p, p ε P ↔ ∃ x y, x ε X ∧ y ε Y ∧ IsOPair p x y

/-- `⟨x, y⟩ ∈ f`. For a function `f` this says `f(x) = y`. -/
def App (f x y : M) : Prop := ∃ p, IsOPair p x y ∧ p ε f

/-- `⟨⟨x, y⟩, z⟩ ∈ f`. For a function `f` of two variables this says `f(x, y) = z`. -/
def App₂ (f x y z : M) : Prop := ∃ p, IsOPair p x y ∧ App f p z

/-- `f` is a function from `X` to `Y`, as a set of ordered pairs. -/
def IsFunc (f X Y : M) : Prop :=
  (∀ p, p ε f → ∃ x y, x ε X ∧ y ε Y ∧ IsOPair p x y) ∧ ∀ x, x ε X → ∃! y, App f x y

/-- `f` is a bijection from `X` onto `Y`. -/
def IsBij (f X Y : M) : Prop :=
  IsFunc f X Y ∧ ∀ y, y ε Y → ∃! x, x ε X ∧ App f x y

/-! ### Natural numbers and sequences -/

/-- `w` contains `∅` and is closed under successor. -/
def IsInductive (w : M) : Prop :=
  (∃ e, IsEmp e ∧ e ε w) ∧ ∀ n, n ε w → ∃ s, IsSucc s n ∧ s ε w

/-- `w = ω`, the least inductive set of `M`. It may be nonstandard. -/
def IsOmega (w : M) : Prop := IsInductive w ∧ ∀ v, IsInductive v → Sub w v

/-- `p ∈ X^ω` -/
def IsPlay (p X : M) : Prop := ∃ w, IsOmega w ∧ IsFunc p w X

/-- `s = p ↾ n` -/
def IsRestr (s p n : M) : Prop := ∀ q, q ε s ↔ q ε p ∧ ∃ k y, k ε n ∧ IsOPair q k y

/-- `S = X^{<ω}`, the set of finite sequences of elements of `X`. -/
def IsFinSeqs (S X : M) : Prop := ∃ w, IsOmega w ∧ ∀ s, s ε S ↔ ∃ n, n ε w ∧ IsFunc s n X

/-- `t = s ⌢ a`: the sequence `s`, which has some length `n`, with the further entry `a` at
place `n`. -/
def IsSnoc (t s a : M) : Prop :=
  ∃ n Y p, IsFunc s n Y ∧ IsOPair p n a ∧ ∀ q, q ε t ↔ q ε s ∨ q = p

/-- `t = 2 = {0, 1}`, the set of bits. -/
def IsTwo (t : M) : Prop := ∃ z o, IsEmp z ∧ IsSucc o z ∧ IsUPair t z o

/-! ### Alternating games -/

/-- `n` is an even natural number: some set contains `0` and `n`, and contains exactly one of
`k`, `k + 1` for each `k < n`. -/
def IsEvenNat (n : M) : Prop := ∃ w e z, IsOmega w ∧ n ε w ∧ IsEmp z ∧ z ε e ∧ n ε e ∧
  ∀ k s, k ε n → IsSucc s k → (s ε e ↔ ¬ k ε e)

/-- `σ` is a function from `X^{<ω}` to `X`. -/
def IsStrategy (σ X : M) : Prop := ∃ S w, IsOmega w ∧
  (∀ s, s ε S ↔ ∃ n, n ε w ∧ IsFunc s n X) ∧ IsFunc σ S X

/-- `p(n) = σ(p ↾ n)` -/
def FollowsAt (σ p n : M) : Prop := ∃ s y, IsRestr s p n ∧ App σ s y ∧ App p n y

/-- Player I, who moves at even stages, follows `σ` in the play `p`. -/
def FollowsI (σ p : M) : Prop := ∀ w n, IsOmega w → n ε w → IsEvenNat n → FollowsAt σ p n

/-- Player II, who moves at odd stages, follows `σ` in the play `p`. -/
def FollowsII (σ p : M) : Prop := ∀ w n, IsOmega w → n ε w → ¬ IsEvenNat n → FollowsAt σ p n

/-- The length-`ω` game with moves in `X`, won by I exactly when the play is in `A`, is
determined. -/
def Determined (X A : M) : Prop :=
  (∃ σ, IsStrategy σ X ∧ ∀ p, IsPlay p X → FollowsI σ p → p ε A) ∨
  (∃ σ, IsStrategy σ X ∧ ∀ p, IsPlay p X → FollowsII σ p → ¬ p ε A)

end Blackwell
