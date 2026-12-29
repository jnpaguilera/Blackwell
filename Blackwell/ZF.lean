import Blackwell.Language

/-!
# The axioms of ZF

ZF without the Axiom of Choice, as a first-order theory. Separation and Replacement are schemas
over all formulas, with arbitrary parameters. The `realize_…` theorems state in ordinary language
what each axiom says in a structure `M`, and are the way to check that the encoding is correct.
-/

open FirstOrder Language

universe u

namespace Blackwell

def extensionalityAx : setLang.Sentence := ∀' ∀' ((∀' (fMem 2 0 ⇔ fMem 2 1)) ⟹ fEq 0 1)

def foundationAx : setLang.Sentence :=
  ∀' ((∃' fMem 1 0) ⟹ ∃' (fMem 1 0 ⊓ ∀' (fMem 2 0 ⟹ ∼(fMem 2 1))))

def pairingAx : setLang.Sentence := ∀' ∀' ∃' ∀' (fMem 3 2 ⇔ (fEq 3 0 ⊔ fEq 3 1))

def unionAx : setLang.Sentence := ∀' ∃' ∀' (fMem 2 1 ⇔ ∃' (fMem 3 0 ⊓ fMem 2 3))

def powersetAx : setLang.Sentence := ∀' ∃' ∀' (fMem 2 1 ⇔ ∀' (fMem 3 2 ⟹ fMem 3 0))

def infinityAx : setLang.Sentence :=
  ∃' ((∃' (fMem 1 0 ⊓ ∀' ∼(fMem 2 1))) ⊓
    ∀' (fMem 1 0 ⟹ ∃' (fMem 2 0 ⊓ ∀' (fMem 3 2 ⇔ (fMem 3 1 ⊔ fEq 3 1)))))

/-- Separation for `φ`, whose variables are `n` parameters and the element being tested. -/
def separationAx {n : ℕ} (φ : setLang.Formula (Fin n ⊕ Unit)) : setLang.Sentence :=
  (∀' ∃' ∀' (fMem (n := n + 3) ⟨n + 2, by omega⟩ ⟨n + 1, by omega⟩ ⇔
     (fMem ⟨n + 2, by omega⟩ ⟨n, by omega⟩ ⊓
      inst (Sum.elim (Fin.castLE (by omega)) (fun _ => ⟨n + 2, by omega⟩)) φ))).alls

/-- Replacement for `φ`, whose variables are `n` parameters, the argument (`false`) and the
value (`true`). Only functionality on the given set is required. -/
def replacementAx {n : ℕ} (φ : setLang.Formula (Fin n ⊕ Bool)) : setLang.Sentence :=
  (∀' ((∀' (fMem (n := n + 2) ⟨n + 1, by omega⟩ ⟨n, by omega⟩ ⟹
        ∃' ∀' (inst (k := n + 4) (Sum.elim (Fin.castLE (by omega))
                 (fun b => cond b ⟨n + 3, by omega⟩ ⟨n + 1, by omega⟩)) φ ⇔
               fEq ⟨n + 3, by omega⟩ ⟨n + 2, by omega⟩))) ⟹
      ∃' ∀' (fMem (n := n + 3) ⟨n + 2, by omega⟩ ⟨n + 1, by omega⟩ ⇔
        ∃' (fMem (n := n + 4) ⟨n + 3, by omega⟩ ⟨n, by omega⟩ ⊓
            inst (Sum.elim (Fin.castLE (by omega))
              (fun b => cond b ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩)) φ)))).alls

/-- The axioms of ZF. There is no choice axiom. -/
inductive IsZFAxiom : setLang.Sentence → Prop
  | extensionality : IsZFAxiom extensionalityAx
  | foundation : IsZFAxiom foundationAx
  | pairing : IsZFAxiom pairingAx
  | union : IsZFAxiom unionAx
  | powerset : IsZFAxiom powersetAx
  | infinity : IsZFAxiom infinityAx
  | separation {n : ℕ} (φ : setLang.Formula (Fin n ⊕ Unit)) : IsZFAxiom (separationAx φ)
  | replacement {n : ℕ} (φ : setLang.Formula (Fin n ⊕ Bool)) : IsZFAxiom (replacementAx φ)

/-- Zermelo–Fraenkel set theory, without choice. -/
def ZF : setLang.Theory := {φ | IsZFAxiom φ}

variable {M : Type u} [setLang.Structure M]

theorem realize_extensionalityAx :
    M ⊨ extensionalityAx ↔ ∀ a b : M, (∀ x, x ε a ↔ x ε b) → a = b := by
  simp [extensionalityAx, Sentence.Realize, Formula.Realize]; rfl

theorem realize_foundationAx :
    M ⊨ foundationAx ↔ ∀ a : M, (∃ x, x ε a) → ∃ x, x ε a ∧ ∀ y, y ε a → ¬ y ε x := by
  simp [foundationAx, Sentence.Realize, Formula.Realize]; rfl

theorem realize_pairingAx :
    M ⊨ pairingAx ↔ ∀ a b : M, ∃ c, ∀ x, x ε c ↔ x = a ∨ x = b := by
  simp [pairingAx, Sentence.Realize, Formula.Realize]; rfl

theorem realize_unionAx :
    M ⊨ unionAx ↔ ∀ a : M, ∃ b, ∀ x, x ε b ↔ ∃ y, y ε a ∧ x ε y := by
  simp [unionAx, Sentence.Realize, Formula.Realize]; rfl

theorem realize_powersetAx :
    M ⊨ powersetAx ↔ ∀ a : M, ∃ b, ∀ x, x ε b ↔ ∀ y, y ε x → y ε a := by
  simp [powersetAx, Sentence.Realize, Formula.Realize]; rfl

theorem realize_infinityAx :
    M ⊨ infinityAx ↔ ∃ w : M, (∃ e, e ε w ∧ ∀ x, ¬ x ε e) ∧
      ∀ n, n ε w → ∃ s, s ε w ∧ ∀ x, x ε s ↔ x ε n ∨ x = n := by
  simp [infinityAx, Sentence.Realize, Formula.Realize]; rfl

theorem realize_separationAx {n : ℕ} (φ : setLang.Formula (Fin n ⊕ Unit)) :
    M ⊨ separationAx φ ↔ ∀ (ps : Fin n → M) (a : M),
      ∃ b, ∀ x, x ε b ↔ x ε a ∧ φ.Realize (Sum.elim ps fun _ => x) := by
  unfold separationAx Sentence.Realize
  rw [BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_fMem, realize_inst]
  refine forall_congr' fun ps => forall_congr' fun a => exists_congr fun b =>
    forall_congr' fun x => ?_
  have e : (Fin.snoc (Fin.snoc (Fin.snoc ps a) b) x : Fin (n + 3) → M) ∘
      (Sum.elim (Fin.castLE (by omega)) (fun _ => ⟨n + 2, by omega⟩)) =
        Sum.elim ps fun _ : Unit => x := by
    funext z
    rcases z with z | z
    · simp [Fin.snoc, show z.val < n + 2 by omega, show z.val < n + 1 by omega]; rfl
    · simp [Fin.snoc]
  rw [e]
  simp [Fin.snoc]

theorem realize_replacementAx {n : ℕ} (φ : setLang.Formula (Fin n ⊕ Bool)) :
    M ⊨ replacementAx φ ↔ ∀ (ps : Fin n → M) (a : M),
      (∀ x, x ε a → ∃ z, ∀ y, φ.Realize (Sum.elim ps fun b => cond b y x) ↔ y = z) →
      ∃ b, ∀ y, y ε b ↔ ∃ x, x ε a ∧ φ.Realize (Sum.elim ps fun b => cond b y x) := by
  unfold replacementAx Sentence.Realize
  rw [BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_fMem, realize_inst,
    realize_fEq]
  have e₁ : ∀ (ps : Fin n → M) (a x z y : M),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps a) x) z) y : Fin (n + 4) → M) ∘
        (Sum.elim (Fin.castLE (by omega))
          (fun b => cond b ⟨n + 3, by omega⟩ ⟨n + 1, by omega⟩)) =
        Sum.elim ps fun b : Bool => cond b y x := by
    intros; funext t
    rcases t with t | t
    · simp [Fin.snoc, show t.val < n + 3 by omega, show t.val < n + 2 by omega,
        show t.val < n + 1 by omega]; rfl
    · cases t <;> simp [Fin.snoc]
  have e₂ : ∀ (ps : Fin n → M) (a b y x : M),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps a) b) y) x : Fin (n + 4) → M) ∘
        (Sum.elim (Fin.castLE (by omega))
          (fun b => cond b ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩)) =
        Sum.elim ps fun b : Bool => cond b y x := by
    intros; funext t
    rcases t with t | t
    · simp [Fin.snoc, show t.val < n + 3 by omega, show t.val < n + 2 by omega,
        show t.val < n + 1 by omega]; rfl
    · cases t <;> simp [Fin.snoc]
  simp only [e₁, e₂]
  simp [Fin.snoc]

end Blackwell
