import Blackwell.ZF
import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# Models of our ZF are models of Foundation's ZF

Let `(M, ε)` be any nonempty structure satisfying `Blackwell.ZF`. We regard it as a structure for
the Foundation library with **the same elements and the same membership relation** (`mem_iff` holds
by definition) and prove that it satisfies Foundation's `𝗭𝗙`: this is `models_ZF`. Nothing is
assumed about `M`, which may be ill-founded or have a nonstandard `ω`.

The two libraries write formulas differently, so the two schemas need an argument.

* `translate` turns a Foundation formula into one of ours, and `realize_translate` shows that the
  translation is true in `M` exactly when the original is.
* In Foundation, the parameters of a formula `φ` are free variables `a₀, a₁, a₂, …`, of which only
  those with index below `φ.fvSup` can occur. Our schemas list their parameters explicitly, so `φ`
  is given `φ.fvSup` parameters.
* `separationFormula φ` and `replacementFormula φ` are the resulting instances of our schemas. Each
  instance of a Foundation schema follows from this one instance of ours
  (`models_separationSchema`, `models_replacementSchema`).

No definition used in the main statement depends on this file.
-/

universe u

namespace Blackwell.ToFoundation

open FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### The same structure, seen by Foundation -/

section

variable {M : Type u} [setLang.Structure M]

/-- `M` as a structure of the Foundation library: the elements are those of `M`, and `x ∈ y` is
defined to mean `x ε y`. Active only where the namespace `Blackwell.ToFoundation` is open. -/
scoped instance setStructure : FFL.SetStructure M := ⟨fun y x => x ε y⟩

lemma mem_iff (x y : M) : x ∈ y ↔ x ε y := Iff.rfl

/-- Foundation's membership symbol is interpreted by the membership relation of `M`. -/
lemma rel_mem_iff (v : Fin 2 → M) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.mem v ↔ v 0 ε v 1 := Iff.rfl

/-- Foundation's equality symbol is interpreted by true equality. -/
lemma rel_eq_iff (v : Fin 2 → M) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.eq v ↔ v 0 = v 1 := Iff.rfl

end

/-! ### Translating formulas -/

/-- Foundation numbers bound variables from the innermost quantifier outwards; we number them from
the outermost inwards. Hence the reversal `i.rev`. -/
def translateTerm {ξ : Type} {n : ℕ} : SetTheorySemiterm ξ n → setLang.Term (ξ ⊕ Fin n)
  | .bvar i => .var (.inr i.rev)
  | .fvar a => .var (.inl a)
  | .func f _ => f.elim

/-- The atomic formula `s ∈ t`. -/
def memFormula {ξ : Type} {n : ℕ} (s t : setLang.Term (ξ ⊕ Fin n)) : setLang.BoundedFormula ξ n :=
  FirstOrder.Language.Relations.boundedFormula₂ (SetRel.mem : setLang.Relations 2) s t

/-- A Foundation formula, written in our language. Free variables keep their names. -/
def translate {ξ : Type} : {n : ℕ} → SetTheorySemiformula ξ n → setLang.BoundedFormula ξ n
  | _, .verum => ⊤
  | _, .falsum => ⊥
  | _, .rel .eq ts => (translateTerm (ts 0)).bdEqual (translateTerm (ts 1))
  | _, .rel .mem ts => memFormula (translateTerm (ts 0)) (translateTerm (ts 1))
  | _, .nrel .eq ts => ((translateTerm (ts 0)).bdEqual (translateTerm (ts 1))).not
  | _, .nrel .mem ts => (memFormula (translateTerm (ts 0)) (translateTerm (ts 1))).not
  | _, .and φ ψ => translate φ ⊓ translate ψ
  | _, .or φ ψ => translate φ ⊔ translate ψ
  | _, .all φ => (translate φ).all
  | _, .exs φ => (translate φ).ex

variable {M : Type u} [setLang.Structure M]

lemma realize_translateTerm {ξ : Type} {n : ℕ} (t : SetTheorySemiterm ξ n) (e : ξ → M)
    (xs : Fin n → M) :
    (translateTerm t).realize (Sum.elim e xs) = t.val (fun i => xs i.rev) e := by
  cases t with
  | bvar i => simp [translateTerm]
  | fvar a => simp [translateTerm]
  | func f _ => exact f.elim

lemma realize_memFormula {ξ : Type} {n : ℕ} (s t : setLang.Term (ξ ⊕ Fin n)) (e : ξ → M)
    (xs : Fin n → M) :
    (memFormula s t).Realize e xs ↔ s.realize (Sum.elim e xs) ε t.realize (Sum.elim e xs) := by
  unfold memFormula Mem
  exact FirstOrder.Language.BoundedFormula.realize_rel₂

omit [setLang.Structure M] in
lemma cons_rev {n : ℕ} (xs : Fin n → M) (x : M) :
    (x :> fun i => xs i.rev) = fun i => (Fin.snoc xs x : Fin (n + 1) → M) i.rev := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.rev_succ]

/-- The translation preserves truth, for every formula and all values of its variables. -/
theorem realize_translate {ξ : Type} {n : ℕ} (φ : SetTheorySemiformula ξ n) (e : ξ → M)
    (xs : Fin n → M) :
    (translate φ).Realize e xs ↔ φ.Eval (fun i => xs i.rev) e := by
  induction φ with
  | verum => exact iff_of_true (by simp [translate]) (by exact trivial)
  | falsum => exact iff_of_false (by simp [translate]) (by exact id)
  | rel R ts =>
    cases R with
    | eq =>
      simp only [translate, FirstOrder.Language.BoundedFormula.realize_bdEqual,
        realize_translateTerm, Semiformula.eval_rel']
      exact Iff.rfl
    | mem =>
      simp only [translate, realize_memFormula, realize_translateTerm, Semiformula.eval_rel']
      exact Iff.rfl
  | nrel R ts =>
    cases R with
    | eq =>
      simp only [translate, FirstOrder.Language.BoundedFormula.realize_not,
        FirstOrder.Language.BoundedFormula.realize_bdEqual,
        realize_translateTerm, Semiformula.eval_nrel']
      exact Iff.rfl
    | mem =>
      simp only [translate, FirstOrder.Language.BoundedFormula.realize_not, realize_memFormula,
        realize_translateTerm, Semiformula.eval_nrel']
      exact Iff.rfl
  | and φ ψ h₁ h₂ =>
    simp only [translate, FirstOrder.Language.BoundedFormula.realize_inf, h₁, h₂]
    exact Iff.rfl
  | or φ ψ h₁ h₂ =>
    simp only [translate, FirstOrder.Language.BoundedFormula.realize_sup, h₁, h₂]
    exact Iff.rfl
  | all φ h =>
    simp only [translate, FirstOrder.Language.BoundedFormula.realize_all, h, ← cons_rev]
    exact Iff.rfl
  | exs φ h =>
    simp only [translate, FirstOrder.Language.BoundedFormula.realize_ex, h, ← cons_rev]
    exact Iff.rfl

/-- The translation of `φ`, with its free variables renamed by `g` and its `k` remaining variables
renamed by `h`. -/
def translateWith {ξ β : Type} {k : ℕ} (φ : SetTheorySemiformula ξ k) (g : ξ → β)
    (h : Fin k → β) : setLang.Formula β :=
  (translate φ).toFormula.relabel (Sum.elim g fun i => h i.rev)

lemma realize_translateWith {ξ β : Type} {k : ℕ} (φ : SetTheorySemiformula ξ k) (g : ξ → β)
    (h : Fin k → β) (e : β → M) :
    (translateWith φ g h).Realize e ↔ φ.Eval (fun i => e (h i)) (fun a => e (g a)) := by
  unfold translateWith
  rw [FirstOrder.Language.Formula.realize_relabel,
    FirstOrder.Language.BoundedFormula.realize_toFormula, realize_translate]
  simp [Function.comp_def]

/-! ### Parameters -/

/-- The place of the parameter `aᵢ` in a list of `N` parameters. An index `i ≥ N` is sent to the
arbitrary place `b`; this is harmless because such an `aᵢ` does not occur in the formulas below. -/
def paramPlace (N : ℕ) {β : Type} (b : β) (i : ℕ) : Fin N ⊕ β :=
  if h : i < N then .inl ⟨i, h⟩ else .inr b

/-- Only the parameters with index below `φ.fvSup` matter for the truth of `φ`. -/
lemma eval_paramPlace {k : ℕ} (φ : SetTheorySemiproposition k) {β : Type} (b : β) (f : ℕ → M)
    (g : β → M) (v : Fin k → M) :
    φ.Eval v (fun i => Sum.elim (fun j : Fin φ.fvSup => f j) g (paramPlace φ.fvSup b i)) ↔
      φ.Eval v f :=
  Semiformula.eval_iff_of_funEqOn φ fun i hi => by
    simp [paramPlace, Semiformula.lt_fvSup_of_fvar? hi]

/-! ### Separation -/

/-- The Foundation formula `φ(x, a₀, a₁, …)` as a formula for our Separation schema: `φ.fvSup`
parameters, and the element `x` being tested. -/
def separationFormula (φ : SetTheorySemiproposition 1) : setLang.Formula (Fin φ.fvSup ⊕ Unit) :=
  translateWith φ (paramPlace _ ()) fun _ => .inr ()

lemma realize_separationFormula (φ : SetTheorySemiproposition 1) (f : ℕ → M) (x : M) :
    (separationFormula φ).Realize (Sum.elim (fun j => f j) fun _ => x) ↔ φ.Eval ![x] f := by
  unfold separationFormula
  rw [realize_translateWith, eval_paramPlace]
  simp [Matrix.constant_eq_singleton]

/-- What an instance of Foundation's Separation schema says in `M`. -/
lemma models_separationSchema_iff [Nonempty M] (φ : SetTheorySemiproposition 1) :
    M↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ ↔
      ∀ (f : ℕ → M) (a : M), ∃ b, ∀ x, x ε b ↔ x ε a ∧ φ.Eval ![x] f := by
  simp [models_iff, Axiom.separationSchema, mem_iff]

/-- **Separation carries over**: Foundation's instance for `φ` follows from our instance for
`separationFormula φ`. -/
theorem models_separationSchema [Nonempty M] (φ : SetTheorySemiproposition 1)
    (h : M ⊨ separationAx (separationFormula φ)) :
    M↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  refine (models_separationSchema_iff φ).2 fun f a => ?_
  obtain ⟨b, hb⟩ := (realize_separationAx _).1 h (fun j => f j) a
  exact ⟨b, fun x => (hb x).trans (and_congr_right' (realize_separationFormula φ f x))⟩

/-! ### Replacement -/

/-- The Foundation formula `φ(x, y, a₀, a₁, …)` as a formula for our Replacement schema:
`φ.fvSup` parameters, the argument `x` (`false`) and the value `y` (`true`). -/
def replacementFormula (φ : SetTheorySemiproposition 2) : setLang.Formula (Fin φ.fvSup ⊕ Bool) :=
  translateWith φ (paramPlace _ false) ![.inr false, .inr true]

lemma realize_replacementFormula (φ : SetTheorySemiproposition 2) (f : ℕ → M) (x y : M) :
    (replacementFormula φ).Realize (Sum.elim (fun j => f j) fun b => cond b y x) ↔
      φ.Eval ![x, y] f := by
  unfold replacementFormula
  rw [realize_translateWith, eval_paramPlace]
  apply iff_of_eq
  congr 2
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

/-- What an instance of Foundation's Replacement schema says in `M`. -/
lemma models_replacementSchema_iff [Nonempty M] (φ : SetTheorySemiproposition 2) :
    M↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ ↔
      ∀ f : ℕ → M, (∀ x, ∃! y, φ.Eval ![x, y] f) →
        ∀ a, ∃ b, ∀ y, y ε b ↔ ∃ x, x ε a ∧ φ.Eval ![x, y] f := by
  simp [models_iff, Axiom.replacementSchema, mem_iff]

/-- **Replacement carries over**: Foundation's instance for `φ` follows from our instance for
`replacementFormula φ`. Foundation assumes that `φ` defines a function on the whole universe; ours
assumes this only on the given set `a`, so our instance applies. -/
theorem models_replacementSchema [Nonempty M] (φ : SetTheorySemiproposition 2)
    (h : M ⊨ replacementAx (replacementFormula φ)) :
    M↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  refine (models_replacementSchema_iff φ).2 fun f hφ a => ?_
  have hr := (realize_replacementAx _).1 h (fun j => f j) a
  simp only [realize_replacementFormula φ f] at hr
  refine hr fun x _ => ?_
  obtain ⟨z, hz, huniq⟩ := hφ x
  exact ⟨z, fun y => ⟨huniq y, fun hy => hy ▸ hz⟩⟩

/-! ### The main result -/

/-- Every model of our ZF, with the same elements and the same membership relation, is a model of
Foundation's `𝗭𝗙`. -/
theorem models_ZF [Nonempty M] (hM : M ⊨ ZF) : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  have hext := realize_extensionalityAx.1 (hM.realize_of_mem _ .extensionality)
  refine ⟨fun {σ} hσ => ?_⟩
  rcases hσ with (hσ | hσ) | hσ
  · cases hσ with
    | equality φ hφ =>
      -- `=` is interpreted by true equality in `M`
      exact Theory.models M (𝗘𝗤 ℒₛₑₜ) hφ
    | empty_set =>
      obtain ⟨-, ⟨e, -, he⟩, -⟩ := realize_infinityAx.1 (hM.realize_of_mem _ .infinity)
      suffices ∃ e : M, ∀ x, ¬ x ε e by
        simpa [models_iff, SetTheory.IsEmpty, mem_iff] using this
      exact ⟨e, he⟩
    | extensionality =>
      suffices ∀ a b : M, a = b ↔ ∀ x, x ε a ↔ x ε b by
        simpa [models_iff, mem_iff] using this
      exact fun a b => ⟨fun h x => by rw [h], hext a b⟩
    | pairing =>
      simpa [models_iff, mem_iff] using
        realize_pairingAx.1 (hM.realize_of_mem _ .pairing)
    | union =>
      simpa [models_iff, mem_iff] using
        realize_unionAx.1 (hM.realize_of_mem _ .union)
    | power_set =>
      simpa [models_iff, mem_iff, subset_def] using
        realize_powersetAx.1 (hM.realize_of_mem _ .powerset)
    | infinity =>
      -- Foundation asks that every empty set and every successor belong to `w`; ours provides one
      -- of each, and by Extensionality there is only one
      obtain ⟨w, ⟨e, hew, he⟩, hw⟩ := realize_infinityAx.1 (hM.realize_of_mem _ .infinity)
      suffices ∃ w : M, (∀ e, (∀ x, ¬ x ε e) → e ε w) ∧
          ∀ n, n ε w → ∀ s, (∀ x, x ε s ↔ x = n ∨ x ε n) → s ε w by
        simpa [models_iff, SetTheory.IsEmpty, val_isSucc_iff, mem_iff] using this
      refine ⟨w, fun e' he' => ?_, fun n hn s hs => ?_⟩
      · rwa [hext e' e fun x => iff_of_false (he' x) (he x)]
      · obtain ⟨s', hs'w, hs'⟩ := hw n hn
        rwa [hext s s' fun x => (hs x).trans (or_comm.trans (hs' x).symm)]
    | foundation =>
      suffices ∀ a : M, (∃ x, x ε a) → ∃ x, x ε a ∧ ∀ y, y ε a → ¬ y ε x by
        simpa [models_iff, isNonempty_def, mem_iff] using this
      exact realize_foundationAx.1 (hM.realize_of_mem _ .foundation)
  · obtain ⟨φ⟩ := hσ
    exact models_separationSchema φ (hM.realize_of_mem _ (.separation _))
  · obtain ⟨φ⟩ := hσ
    exact models_replacementSchema φ (hM.realize_of_mem _ (.replacement _))

/-- A test of `models_ZF`: Foundation's Replacement theorem, applied in a model of our ZF to the
operation `x ↦ x ∪ {p}` with parameter `p`. The conclusion mentions only `ε`. -/
example [Nonempty M] (hM : M ⊨ ZF) (a p : M) :
    ∃ b, ∀ y, y ε b ↔ ∃ x, x ε a ∧ ∀ z, z ε y ↔ z = p ∨ z ε x := by
  have := models_ZF hM
  obtain ⟨b, hb⟩ := replacement_exists a (fun x => insert p x) (by definability)
  refine ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => ?_)⟩
  simp [mem_ext_iff, ← mem_iff]

end Blackwell.ToFoundation
