import Mathlib.ModelTheory.Satisfiability

/-!
# The language of set theory

One binary relation symbol, written `x ε y` in a structure `M`. We also set up a convenient way
of writing concrete formulas: a formula with `n` variables in scope refers to them by their index
in `Fin n`, a quantifier adds the new variable `Fin.last n`, and an old variable `a` is written
`a⁺` under the new quantifier.
-/

open FirstOrder Language

universe u

namespace Blackwell

/-- The only symbol of the language of set theory is membership. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The first-order language of set theory. -/
def setLang : Language.{0, 0} := ⟨fun _ => Empty, SetRel⟩

/-- Formulas of set theory with `n` variables in scope. -/
abbrev Fml (n : ℕ) := setLang.BoundedFormula Empty n

@[inherit_doc] scoped postfix:max "⁺" => Fin.castSucc

/-- The formula `xᵢ ∈ xⱼ`. -/
def fMem {n : ℕ} (i j : Fin n) : Fml n :=
  Relations.boundedFormula₂ (SetRel.mem : setLang.Relations 2) (&i) (&j)

/-- The formula `xᵢ = xⱼ`. -/
def fEq {n : ℕ} (i j : Fin n) : Fml n := Term.bdEqual (&i) (&j)

/-- Put a formula with free variables `β` into a context of `k` variables. -/
def inst {β : Type} {k : ℕ} (g : β → Fin k) (φ : setLang.Formula β) : Fml k :=
  BoundedFormula.relabel (n := k) (k := 0) (fun b => Sum.inr (g b)) φ

variable {M : Type u} [setLang.Structure M]

/-- Membership in a structure for the language of set theory. -/
def Mem (x y : M) : Prop := Structure.RelMap (L := setLang) SetRel.mem ![x, y]

@[inherit_doc] scoped infix:50 " ε " => Mem

@[simp] lemma realize_fMem {n : ℕ} (i j : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (fMem i j).Realize v xs ↔ xs i ε xs j := by
  unfold fMem Mem
  exact BoundedFormula.realize_rel₂

@[simp] lemma realize_fEq {n : ℕ} (i j : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (fEq i j).Realize v xs ↔ xs i = xs j := by simp [fEq]

@[simp] lemma realize_inst {β : Type} {k : ℕ} (g : β → Fin k) (φ : setLang.Formula β)
    (v : Empty → M) (xs : Fin k → M) : (inst g φ).Realize v xs ↔ φ.Realize (xs ∘ g) := by
  unfold inst
  rw [BoundedFormula.realize_relabel]
  unfold Formula.Realize
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

end Blackwell
