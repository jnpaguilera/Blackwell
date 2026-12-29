import Blackwell.Sentences
import Blackwell.ToFoundation

/-!
# From truth in all models to a derivation

The main statement speaks about all models of ZF. Here it is proved equivalent to the existence of a
formal derivation from the axioms of ZF, in the sequent calculus of the Foundation library, whose
completeness theorem is used.

* `toFoundation` writes a formula of this project in Foundation's syntax, and `eval_toFoundation`
  proves that the meaning does not change.
* `models_ZF_of_foundation`, together with `ToFoundation.models_ZF`, shows that the axioms of ZF in
  `Blackwell.ZF` and Foundation's `𝗭𝗙` have the same models.
* `determinacyStatement_iff_derivable`: the main statement holds if and only if the implication from
  binary Blackwell determinacy to the axiom of determinacy is derivable from `𝗭𝗙`.
-/

universe u

namespace Blackwell

namespace ToFoundation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- A variable of this project's language, in Foundation's syntax. -/
def toTerm {ξ : Type*} {n : ℕ} : setLang.Term (ξ ⊕ Fin n) → SetTheorySemiterm ξ n
  | .var (.inl a) => .fvar a
  | .var (.inr i) => .bvar i.rev
  | .func f _ => f.elim

/-- A formula of this project's language, in Foundation's syntax. -/
def toFoundation {ξ : Type*} : {n : ℕ} → setLang.BoundedFormula ξ n → SetTheorySemiformula ξ n
  | _, .falsum => ⊥
  | _, .equal t s => .rel .eq ![toTerm t, toTerm s]
  | _, .rel (l := 2) .mem ts => .rel .mem ![toTerm (ts 0), toTerm (ts 1)]
  | _, .imp φ ψ => toFoundation φ 🡒 toFoundation ψ
  | _, .all φ => .all (toFoundation φ)

variable {M : Type u} [setLang.Structure M]

lemma val_toTerm {ξ : Type*} {n : ℕ} (t : setLang.Term (ξ ⊕ Fin n)) (e : ξ → M) (xs : Fin n → M) :
    (toTerm t).val (fun i => xs i.rev) e = t.realize (Sum.elim e xs) := by
  cases t with
  | var a => rcases a with a | i <;> simp [toTerm]
  | func f _ => exact f.elim

/-- The translation preserves truth. -/
theorem eval_toFoundation {ξ : Type*} {n : ℕ} (φ : setLang.BoundedFormula ξ n) (e : ξ → M)
    (xs : Fin n → M) :
    (toFoundation φ).Eval (fun i => xs i.rev) e ↔ φ.Realize e xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    simp only [toFoundation, Semiformula.eval_rel', rel_eq_iff]
    exact iff_of_eq (congrArg₂ Eq (val_toTerm t e xs) (val_toTerm s e xs))
  | rel R ts =>
    cases R with
    | mem =>
      simp only [toFoundation, Semiformula.eval_rel', rel_mem_iff]
      refine (iff_of_eq (congrArg₂ Mem (val_toTerm (ts 0) e xs) (val_toTerm (ts 1) e xs))).trans ?_
      exact iff_of_eq (congrArg (FirstOrder.Language.Structure.RelMap (L := setLang) (M := M)
        SetRel.mem) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  | imp φ ψ h₁ h₂ =>
    refine Iff.trans ?_ (imp_congr (h₁ xs) (h₂ xs))
    simp [toFoundation]
  | all φ h =>
    refine forall_congr' fun x => ?_
    rw [cons_rev]
    exact h _

/-- A sentence of this project's language, in Foundation's syntax. -/
def toSentence (σ : setLang.Sentence) : SetTheorySentence := toFoundation σ

theorem models_toSentence [Nonempty M] (σ : setLang.Sentence) :
    M↓[ℒₛₑₜ] ⊧ toSentence σ ↔ M ⊨ σ := by
  rw [models_iff]
  refine Iff.trans (iff_of_eq ?_) (eval_toFoundation σ (default : Empty → M) ![])
  exact congrArg₂ (fun a b => Semiformula.Eval a b (toFoundation σ)) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- A structure of the Foundation library, as a structure for this project's language. -/
@[instance_reducible] def ofSetStructure (M : Type u) [FFL.SetStructure M] :
    setLang.Structure M where
  funMap f _ := f.elim
  RelMap | .mem, v => v 0 ∈ v 1

/-! ### Foundation's axioms give ours -/

section

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- A formula of this project with parameters in `M`, as a relation in the sense of Foundation. -/
lemma definable_realize {k : ℕ} {β : Type} (φ : setLang.Formula (β ⊕ Fin k)) (ps : β → M) :
    (ℒₛₑₜ).Definable fun v : Fin k → M => φ.Realize (Sum.elim ps v) := by
  refine ⟨(Rew.bind (fun i => i.elim0)
    (Sum.elim (fun b => .fvar (ps b)) fun i => .bvar i)) ▹ toFoundation φ, fun v => ?_⟩
  rw [Semiformula.eval_rew]
  refine Iff.trans (iff_of_eq ?_) (eval_toFoundation φ (Sum.elim ps v) _)
  refine congrArg₂ (fun a b => Semiformula.Eval a b (toFoundation φ)) (Subsingleton.elim _ _) ?_
  funext b
  rcases b with b | i <;> simp

/-- Conversely to `models_ZF`: a model of Foundation's `𝗭𝗙` satisfies the axioms of this project. -/
theorem models_ZF_of_foundation : M ⊨ ZF := by
  refine (FirstOrder.Language.Theory.model_iff _).2 fun σ hσ => ?_
  cases hσ with
  | extensionality =>
    exact realize_extensionalityAx.2 fun a b h => mem_ext_iff.2 h
  | foundation =>
    refine realize_foundationAx.2 fun a ha => ?_
    have : IsNonempty a := ⟨ha⟩
    exact SetTheory.foundation a
  | pairing => exact realize_pairingAx.2 pairing_exists
  | union =>
    exact realize_unionAx.2 union_exists
  | powerset => exact realize_powersetAx.2 power_exists
  | infinity =>
    refine realize_infinityAx.2 ⟨ω, ⟨∅, empty_mem_ω (V := M), ?_⟩, fun n hn => ?_⟩
    · intro x hx
      exact not_mem_empty (V := M) hx
    · exact ⟨succ n, ω_succ_closed (V := M) hn, fun x => (mem_succ_iff (V := M)).trans or_comm⟩
  | @separation n φ =>
    refine (realize_separationAx φ).2 fun ps a => ?_
    refine separation_exists a _ ?_
    refine (definable_realize (k := 1) (φ.relabel (Sum.map id fun _ => 0)) ps).of_iff fun v => ?_
    rw [FirstOrder.Language.Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with z | z <;> rfl
  | @replacement n φ =>
    refine (realize_replacementAx φ).2 fun ps a h => ?_
    refine replacement_rel_exists_of_mem_existsUnique a
      (fun x y => φ.Realize (Sum.elim ps fun b => cond b y x)) ?_ ?_
    · intro x hx
      obtain ⟨z, hz⟩ := h x hx
      exact ⟨z, (hz z).2 rfl, fun y hy => (hz y).1 hy⟩
    · refine (definable_realize (k := 2)
        (φ.relabel (Sum.map id fun b => cond b 1 0)) ps).of_iff fun v => ?_
      rw [FirstOrder.Language.Formula.realize_relabel]
      refine iff_of_eq (congrArg _ ?_)
      funext z
      rcases z with z | z
      · rfl
      · cases z <;> rfl

end

/-! ### The derivation -/

/-- The implication from binary Blackwell determinacy to `σ`. -/
def implication (σ : setLang.Sentence) : setLang.Sentence := blackwellSentence.imp σ

lemma realize_implication (σ : setLang.Sentence) :
    M ⊨ implication σ ↔ (BlackwellDet M → M ⊨ σ) := by
  rw [← realize_blackwellSentence]
  exact Iff.rfl

/-- An implication holds in all models of ZF if and only if it is derivable from ZF. -/
theorem derivable_iff (σ : setLang.Sentence) :
    𝗭𝗙 ⊢ toSentence (implication σ) ↔
      ∀ (M : Type) [setLang.Structure M] [Nonempty M], M ⊨ ZF → BlackwellDet M → M ⊨ σ := by
  constructor
  · intro H M _ _ hM
    have := models_ZF hM
    exact (realize_implication σ).1 ((models_toSentence _).1 (Theory.Proof.sound H ‹_›))
  · intro H
    refine SetTheory.complete 𝗭𝗙 _ fun M s hne hM => ?_
    let _ := ofSetStructure M
    exact (models_toSentence _).2
      ((realize_implication σ).2 (H M (@models_ZF_of_foundation M _ _ hM)))

theorem determinacyStatement_iff_derivable :
    DeterminacyStatement.{0} ↔ 𝗭𝗙 ⊢ toSentence (implication adSentence) := by
  simp only [derivable_iff, realize_adSentence]
  exact Iff.rfl

end ToFoundation

end Blackwell
