import Mathlib.Tactic
import Blackwell.Tactic
import Foundation.FirstOrder.SetTheory.FunctionSet
import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# Coded types

Let `V` be a model of ZF. A *coded type* is a Lean type whose elements are in bijection with the
elements of some set of `V`. A function between coded types is *internal* if its graph is an element
of `V`. This file proves the closure properties of internal functions, each from the axioms of ZF
in `V`. Later files use only these properties and do not mention formulas.

A Lean function between coded types need not be internal. In a nonstandard model, for example, the
set of standard natural numbers is not an element of `V`. All theorems about induction, recursion
and least upper bounds in later files therefore have internality of the data as a hypothesis.
-/

universe u v v₁ v₂ v₃

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

section defs

variable (V : Type u) [SetStructure V]

/-- A bijection between `α` and the elements of a set `carrier` of `V`. -/
class ICode (α : Type v) where
  /-- The set of codes. -/
  carrier : V
  /-- The element of `V` that represents `a`. -/
  code : α → V
  code_inj : ∀ {a b : α}, code a = code b → a = b
  mem_carrier : ∀ x, x ∈ carrier ↔ ∃ a, code a = x

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The graph of `f` is an element of `V`. -/
def Internal {α : Type v₁} {β : Type v₂} [ICode V α] [ICode V β] (f : α → β) : Prop :=
  ∃ g : V, ∀ a b, ⟨ICode.code a, ICode.code b⟩ₖ ∈ g ↔ b = f a

end defs

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {α : Type v} {β : Type v₁} {γ : Type v₂} {δ : Type v₃}
variable [ICode V α] [ICode V β] [ICode V γ] [ICode V δ]

local notation "C" => ICode.carrier (V := V)
local notation "c" => ICode.code (V := V)

@[simp] lemma code_mem (a : α) : c a ∈ C α := (ICode.mem_carrier _).2 ⟨a, rfl⟩

@[simp] lemma code_eq_iff {a b : α} : c a = c b ↔ a = b := ⟨ICode.code_inj, fun h => h ▸ rfl⟩

lemma exists_code {x : V} (h : x ∈ C α) : ∃ a : α, c a = x := (ICode.mem_carrier _).1 h

lemma forall_carrier {P : V → Prop} : (∀ x ∈ C α, P x) ↔ ∀ a : α, P (c a) :=
  ⟨fun h a => h _ (code_mem a), fun h x hx => by obtain ⟨a, rfl⟩ := exists_code hx; exact h a⟩

lemma exists_carrier {P : V → Prop} : (∃ x ∈ C α, P x) ↔ ∃ a : α, P (c a) :=
  ⟨fun ⟨x, hx, h⟩ => by obtain ⟨a, rfl⟩ := exists_code hx; exact ⟨a, h⟩,
    fun ⟨a, h⟩ => ⟨_, code_mem a, h⟩⟩

/-- A function is internal if its graph is described by a formula with parameters in `V`. -/
lemma Internal.of_definable {f : α → β} (P : V → V → Prop) (hP : ℒₛₑₜ-relation P)
    (h : ∀ a b, P (c a) (c b) ↔ b = f a) : Internal V f := by
  refine ⟨{p ∈ C α ×ˢ C β ; ∃ x y, p = ⟨x, y⟩ₖ ∧ P x y}, fun a b => ?_⟩
  rw [← h a b]
  simp only [mem_sep_iff, kpair_mem_iff, code_mem, and_self, kpair_iff, true_and]
  exact ⟨fun ⟨x, y, ⟨h₁, h₂⟩, h⟩ => h₁ ▸ h₂ ▸ h, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩

/-! ### Truth values and products -/

open Classical in
noncomputable instance : ICode V Prop where
  carrier := 2
  code p := if p then 1 else 0
  code_inj := by
    intro a b h
    by_cases ha : a <;> by_cases hb : b <;> simp_all
  mem_carrier x := by
    rw [mem_two_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨False, by simp⟩
      · exact ⟨True, by simp⟩
    · rintro ⟨p, rfl⟩
      by_cases hp : p <;> simp [hp]

noncomputable instance : ICode V Bool where
  carrier := 2
  code p := if p then 1 else 0
  code_inj := by intro a b h; cases a <;> cases b <;> simp_all
  mem_carrier x := by
    rw [mem_two_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    · rintro ⟨p, rfl⟩
      cases p <;> simp

noncomputable instance : ICode V Unit where
  carrier := 1
  code _ := 0
  code_inj := by simp
  mem_carrier x := by simp [one_def, eq_comm]

noncomputable instance : ICode V (α × β) where
  carrier := C α ×ˢ C β
  code p := ⟨c p.1, c p.2⟩ₖ
  code_inj := by rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa using h
  mem_carrier x := by
    rw [mem_prod_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := exists_code hx
      obtain ⟨b, rfl⟩ := exists_code hy
      exact ⟨(a, b), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, code_mem _, _, code_mem _, rfl⟩

lemma code_true : c True = 1 := by simp [ICode.code]
lemma code_false : c False = 0 := by simp [ICode.code]
lemma code_btrue : c true = 1 := by simp [ICode.code]
lemma code_bfalse : c false = 0 := by simp [ICode.code]
lemma code_pair (a : α) (b : β) : c (a, b) = ⟨c a, c b⟩ₖ := rfl

/-- A property is internal if it defines a set of `V`. -/
lemma internal_prop_iff {P : α → Prop} : Internal V P ↔ ∃ S : V, ∀ a, c a ∈ S ↔ P a := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨{x ∈ C α ; ⟨x, 1⟩ₖ ∈ g}, fun a => ?_⟩
    have := hg a True
    rw [code_true] at this
    simp only [mem_sep_iff, code_mem, true_and, this, eq_iff_iff, true_iff]
  · rintro ⟨S, hS⟩
    refine .of_definable (fun x y => (x ∈ S ∧ y = 1) ∨ (x ∉ S ∧ y = 0)) (by definability) ?_
    intro a b
    rw [hS]
    by_cases hb : b
    · have : b = True := by simp [hb]
      subst this
      simp [code_true, eq_comm]
    · have : b = False := by simp [hb]
      subst this
      simp [code_false]

/-- A property is internal if it is described by a formula with parameters. -/
lemma Internal.prop_of_definable {Q : α → Prop} (P : V → Prop) (hP : ℒₛₑₜ-predicate P)
    (h : ∀ a, P (c a) ↔ Q a) : Internal V Q :=
  internal_prop_iff.2 ⟨{x ∈ C α ; P x}, fun a => by simp [h]⟩

/-- A function is internal if its graph is an internal relation. -/
lemma Internal.of_graph {f : α → β} (h : Internal V fun p : α × β => p.2 = f p.1) :
    Internal V f := by
  obtain ⟨S, hS⟩ := internal_prop_iff.1 h
  exact ⟨S, fun a b => hS (a, b)⟩

/-! ### Closure properties -/

lemma Internal.id : Internal V fun x : α => x :=
  .of_definable (fun x y => y = x) (by definability) fun a b => by simp

lemma Internal.const (b : β) : Internal V fun _ : α => b :=
  .of_definable (fun _ y => y = c b) (by definability) fun a b => by simp

lemma Internal.comp {f : β → γ} {g : α → β} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f (g x) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine .of_definable (fun x z => ∃ y ∈ C β, ⟨x, y⟩ₖ ∈ G ∧ ⟨y, z⟩ₖ ∈ F) (by definability) ?_
  intro a b
  rw [exists_carrier]
  simp [hF, hG]

lemma Internal.pair {f : α → β} {g : α → γ} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => (f x, g x) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine .of_definable (fun x z => ∃ y w, z = ⟨y, w⟩ₖ ∧ ⟨x, y⟩ₖ ∈ F ∧ ⟨x, w⟩ₖ ∈ G)
    (by definability) ?_
  rintro a ⟨b₁, b₂⟩
  simp only [code_pair, kpair_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨y, w, ⟨rfl, rfl⟩, h₁, h₂⟩; exact ⟨(hF _ _).1 h₁, (hG _ _).1 h₂⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, (hF _ _).2 rfl, (hG _ _).2 rfl⟩

lemma Internal.fst' : Internal V fun p : α × β => p.1 := by
  refine .of_definable (fun p x => ∃ y, p = ⟨x, y⟩ₖ) (by definability) ?_
  rintro ⟨a, b⟩ a'
  simp [code_pair, eq_comm]

lemma Internal.snd' : Internal V fun p : α × β => p.2 := by
  refine .of_definable (fun p y => ∃ x, p = ⟨x, y⟩ₖ) (by definability) ?_
  rintro ⟨a, b⟩ a'
  simp [code_pair, eq_comm]

lemma Internal.fst {f : α → β × γ} (h : Internal V f) : Internal V fun x => (f x).1 :=
  Internal.fst'.comp h

lemma Internal.snd {f : α → β × γ} (h : Internal V f) : Internal V fun x => (f x).2 :=
  Internal.snd'.comp h

/-- Composition with a function of two variables. -/
lemma Internal.comp₂ {f : β → γ → δ} {g : α → β} {h : α → γ}
    (hf : Internal V fun p : β × γ => f p.1 p.2) (hg : Internal V g) (hh : Internal V h) :
    Internal V fun x => f (g x) (h x) := hf.comp (hg.pair hh)

lemma Internal.and {P Q : α → Prop} (hP : Internal V P) (hQ : Internal V Q) :
    Internal V fun x => P x ∧ Q x := by
  obtain ⟨S, hS⟩ := internal_prop_iff.1 hP
  obtain ⟨T, hT⟩ := internal_prop_iff.1 hQ
  exact .prop_of_definable (fun x => x ∈ S ∧ x ∈ T) (by definability) fun a => by rw [hS, hT]

lemma Internal.not {P : α → Prop} (hP : Internal V P) : Internal V fun x => ¬ P x := by
  obtain ⟨S, hS⟩ := internal_prop_iff.1 hP
  exact .prop_of_definable (fun x => x ∉ S) (by definability) fun a => by rw [hS]

lemma Internal.or {P Q : α → Prop} (hP : Internal V P) (hQ : Internal V Q) :
    Internal V fun x => P x ∨ Q x := by
  simpa only [not_and_or, not_not] using (hP.not.and hQ.not).not

lemma Internal.imp {P Q : α → Prop} (hP : Internal V P) (hQ : Internal V Q) :
    Internal V fun x => P x → Q x := by
  simpa only [imp_iff_not_or] using hP.not.or hQ

lemma Internal.iff {P Q : α → Prop} (hP : Internal V P) (hQ : Internal V Q) :
    Internal V fun x => P x ↔ Q x := by
  simpa only [iff_iff_implies_and_implies] using (hP.imp hQ).and (hQ.imp hP)

lemma Internal.forall {P : α → β → Prop} (hP : Internal V fun p : α × β => P p.1 p.2) :
    Internal V fun x => ∀ y, P x y := by
  obtain ⟨S, hS⟩ := internal_prop_iff.1 hP
  refine .prop_of_definable (fun x => ∀ y ∈ C β, ⟨x, y⟩ₖ ∈ S) (by definability) fun a => ?_
  rw [forall_carrier]
  exact forall_congr' fun b => hS (a, b)

lemma Internal.exists {P : α → β → Prop} (hP : Internal V fun p : α × β => P p.1 p.2) :
    Internal V fun x => ∃ y, P x y := by
  simpa only [not_forall, not_not] using
    (Internal.forall (P := fun x y => ¬ P x y) hP.not).not

lemma Internal.eq {f g : α → β} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f x = g x := by
  have : Internal V fun p : β × β => p.1 = p.2 := by
    refine .prop_of_definable (fun p => ∃ x, p = ⟨x, x⟩ₖ) (by definability) ?_
    rintro ⟨a, b⟩
    simp [code_pair, eq_comm]
  exact this.comp (hf.pair hg)

lemma Internal.ne {f g : α → β} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f x ≠ g x := (hf.eq hg).not

lemma Internal.existsUnique {P : α → β → Prop} (hP : Internal V fun p : α × β => P p.1 p.2) :
    Internal V fun x => ∃! y, P x y := by
  refine Internal.exists (P := fun x y => P x y ∧ ∀ z, P x z → z = y) ?_
  refine hP.and (Internal.forall (P := fun (p : α × β) z => P p.1 z → z = p.2) ?_)
  exact (hP.comp (g := fun p : (α × β) × β => (p.1.1, p.2)) (Internal.fst'.fst.pair .snd')).imp
    (Internal.snd'.eq Internal.fst'.snd)

/-- The graph criterion, with the variables separated. -/
lemma Internal.of_graph' {f : α → β} (R : α → β → Prop) (hR : Internal V fun p : α × β => R p.1 p.2)
    (h : ∀ x y, R x y ↔ y = f x) : Internal V f :=
  .of_graph (by simpa only [h] using hR)

lemma Internal.ite {P : α → Prop} [∀ x, Decidable (P x)] {f g : α → β} (hP : Internal V P)
    (hf : Internal V f) (hg : Internal V g) : Internal V fun x => if P x then f x else g x := by
  refine .of_graph' (fun x y => (P x ∧ y = f x) ∨ (¬ P x ∧ y = g x)) ?_ fun x y => ?_
  · have hP' := hP.comp (Internal.fst' (V := V) (α := α) (β := β))
    exact (hP'.and (Internal.snd'.eq (hf.comp .fst'))).or
      (hP'.not.and (Internal.snd'.eq (hg.comp .fst')))
  · by_cases h : P x <;> simp [h]

/-! ### Unique description -/

open Classical in
/-- The unique `y` with `P y`, if there is exactly one; otherwise a default value. -/
noncomputable def ithe [Inhabited β] (P : β → Prop) : β :=
  if h : ∃! y, P y then h.choose else default

lemma ithe_spec [Inhabited β] {P : β → Prop} (h : ∃! y, P y) : P (ithe P) := by
  rw [ithe, dite_eq_left h]; exact h.choose_spec.1

lemma ithe_eq [Inhabited β] {P : β → Prop} {y : β} (hy : P y) (h : ∀ z, P z → z = y) :
    ithe P = y := h _ (ithe_spec ⟨y, hy, h⟩)

lemma Internal.ithe [Inhabited β] {P : α → β → Prop} (hP : Internal V fun p : α × β => P p.1 p.2) :
    Internal V fun x => ithe (P x) := by
  refine .of_graph' (fun x y => ((∃! z, P x z) ∧ P x y) ∨ (¬ (∃! z, P x z) ∧ y = default))
    ?_ fun x y => ?_
  · have := (Internal.existsUnique hP).comp (Internal.fst' (V := V) (α := α) (β := β))
    exact (this.and hP).or (this.not.and (Internal.snd'.eq (.const _)))
  · by_cases h : ∃! z, P x z
    · simp only [h, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun hy => h.unique hy (ithe_spec h), fun hy => hy ▸ ithe_spec h⟩
    · simp [h, Blackwell.ithe]

/-! ### Function spaces -/

variable (V α β) in
/-- The internal functions from `α` to `β`. An element cannot be formed without a proof that its
graph is an element of `V`. -/
structure IFun where
  /-- The underlying function. -/
  toFun : α → β
  internal : Internal V toFun

instance : FunLike (IFun V α β) α β where
  coe := IFun.toFun
  coe_injective := by rintro ⟨f, _⟩ ⟨g, _⟩ h; congr

@[ext] lemma IFun.ext {f g : IFun V α β} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] lemma IFun.coe_mk (f : α → β) (h : Internal V f) (x : α) : (⟨f, h⟩ : IFun V α β) x = f x :=
  rfl

lemma IFun.exists_set (F : IFun V α β) :
    ∃ g ∈ C β ^ C α, ∀ a b, ⟨c a, c b⟩ₖ ∈ g ↔ b = F a := by
  obtain ⟨g, hg⟩ := F.internal
  refine ⟨{p ∈ C α ×ˢ C β ; p ∈ g}, mem_function.intro (by simp) ?_, fun a b => ?_⟩
  · rw [forall_carrier]
    intro a
    have ha : ⟨c a, c (F a)⟩ₖ ∈ g := (hg a _).2 rfl
    refine ⟨c (F a), by simpa using ha, fun y hy => ?_⟩
    simp only [mem_sep_iff, kpair_mem_iff, code_mem, true_and] at hy
    obtain ⟨b, rfl⟩ := exists_code hy.1
    rw [(hg a b).1 hy.2]; rfl
  · have : (⟨c a, c b⟩ₖ ∈ g ↔ b = F a) := hg a b
    simpa using this

lemma function_set_ext {f g : V} (hf : f ∈ C β ^ C α) (hg : g ∈ C β ^ C α)
    (h : ∀ (a : α) (b : β), ⟨c a, c b⟩ₖ ∈ f → ⟨c a, c b⟩ₖ ∈ g) : f = g := by
  refine function_ext hf hg ?_
  rw [forall_carrier]
  intro a
  rw [forall_carrier]
  exact h a

/-- The function given by an element of `V` that is a function between the sets of codes. -/
lemma exists_ifun {f : V} (hf : f ∈ C β ^ C α) :
    ∃ F : IFun V α β, ∀ a b, ⟨c a, c b⟩ₖ ∈ f ↔ b = F a := by
  have h : ∀ a : α, ∃! b : β, ⟨c a, c b⟩ₖ ∈ f := fun a => by
    obtain ⟨y, hy, hu⟩ := exists_unique_of_mem_function hf (c a) (code_mem a)
    obtain ⟨b, rfl⟩ := exists_code (mem_of_mem_functions hf hy).2
    exact ⟨b, hy, fun b' hb' => ICode.code_inj (hu _ hb')⟩
  have h' : ∀ a b, ⟨c a, c b⟩ₖ ∈ f ↔ b = (h a).choose := fun a b =>
    ⟨fun hb => (h a).unique hb (h a).choose_spec.1, fun hb => hb ▸ (h a).choose_spec.1⟩
  exact ⟨⟨fun a => (h a).choose, f, h'⟩, h'⟩

/-- The code of an internal function is its graph. -/
noncomputable instance : ICode V (IFun V α β) where
  carrier := C β ^ C α
  code F := F.exists_set.choose
  code_inj := by
    intro F G h
    ext a
    have h₁ := (F.exists_set.choose_spec.2 a (F a)).2 rfl
    rw [h] at h₁
    exact (G.exists_set.choose_spec.2 a (F a)).1 h₁
  mem_carrier f := by
    constructor
    · intro hf
      obtain ⟨F, hF⟩ := exists_ifun hf
      refine ⟨F, function_set_ext F.exists_set.choose_spec.1 hf fun a b h => ?_⟩
      exact (hF a b).2 ((F.exists_set.choose_spec.2 a b).1 h)
    · rintro ⟨F, rfl⟩
      exact F.exists_set.choose_spec.1

/-- `⟨a, b⟩` is in the graph of `F` if and only if `b = F(a)`. -/
lemma mem_code_ifun {F : IFun V α β} {a : α} {b : β} : ⟨c a, c b⟩ₖ ∈ c F ↔ b = F a :=
  F.exists_set.choose_spec.2 a b

lemma Internal.app {F : γ → IFun V α β} {g : γ → α} (hF : Internal V F) (hg : Internal V g) :
    Internal V fun x => F x (g x) := by
  have : Internal V fun p : IFun V α β × α => p.1 p.2 := by
    refine .of_definable (fun p y => ∃ f x, p = ⟨f, x⟩ₖ ∧ ⟨x, y⟩ₖ ∈ f) (by definability) ?_
    rintro ⟨F, a⟩ b
    rw [← mem_code_ifun]
    constructor
    · rintro ⟨f, x, h, h'⟩
      rw [code_pair, kpair_iff] at h
      rwa [h.1, h.2]
    · exact fun h => ⟨_, _, rfl, h⟩
  exact this.comp (hF.pair hg)

/-- Currying: a family of functions is internal if it is internal in all variables together. -/
lemma Internal.lam {f : γ → α → β} (h : Internal V fun p : γ × α => f p.1 p.2)
    (h' : ∀ x, Internal V (f x)) : Internal V fun x => (⟨f x, h' x⟩ : IFun V α β) := by
  obtain ⟨g, hg⟩ := h
  refine .of_definable (fun x F => ∀ a ∈ C α, ∀ b ∈ C β, ⟨a, b⟩ₖ ∈ F ↔ ⟨⟨x, a⟩ₖ, b⟩ₖ ∈ g)
    (by definability) fun x F => ?_
  rw [forall_carrier]
  simp only [forall_carrier (α := β), mem_code_ifun]
  have : ∀ a b, ⟨⟨c x, c a⟩ₖ, c b⟩ₖ ∈ g ↔ b = f x a := fun a b => hg (x, a) b
  simp only [this]
  constructor
  · intro h; ext a; exact (h a _).1 rfl
  · rintro rfl a b; rfl

/-- `f` is internal in its second variable for each value of the first. -/
lemma Internal.right {f : γ → α → β} (h : Internal V fun p : γ × α => f p.1 p.2) (x : γ) :
    Internal V (f x) := h.comp ((Internal.const x).pair .id)

lemma Internal.left {f : γ → α → β} (h : Internal V fun p : γ × α => f p.1 p.2) (a : α) :
    Internal V fun x => f x a := h.comp (Internal.id.pair (.const a))

lemma Internal.comp₃ {ε : Type*} [ICode V ε] {f : β → γ → δ → ε} {g : α → β} {h : α → γ} {k : α → δ}
    (hf : Internal V fun p : β × γ × δ => f p.1 p.2.1 p.2.2) (hg : Internal V g)
    (hh : Internal V h) (hk : Internal V k) :
    Internal V fun x => f (g x) (h x) (k x) := hf.comp (hg.pair (hh.pair hk))

/-- Definition by cases according to an internal bit. -/
lemma Internal.bcases {f : γ → Bool} {g h : γ → β} (hf : Internal V f) (hg : Internal V g)
    (hh : Internal V h) : Internal V fun x => cond (f x) (g x) (h x) := by
  classical
  have : (fun x => cond (f x) (g x) (h x)) = fun x => if f x = true then g x else h x := by
    funext x; cases f x <;> simp
  rw [this]
  exact .ite (hf.eq (.const true)) hg hh

lemma Internal.bnot {f : γ → Bool} (hf : Internal V f) : Internal V fun x => !f x := by
  have : (fun x => !f x) = fun x => cond (f x) false true := by funext x; cases f x <;> rfl
  rw [this]; exact hf.bcases (.const _) (.const _)

/-- Every function on `Bool` is internal. -/
lemma Internal.of_bool (f : Bool → β) : Internal V f := by
  have : f = fun x => cond x (f true) (f false) := by funext x; cases x <;> rfl
  rw [this]; exact Internal.id.bcases (.const _) (.const _)

instance [Inhabited β] : Inhabited (IFun V α β) := ⟨⟨fun _ => default, .const _⟩⟩

attribute [internal] Internal.pair Internal.fst Internal.snd Internal.and Internal.or Internal.not
  Internal.iff Internal.imp Internal.forall Internal.exists Internal.eq Internal.ne
  Internal.existsUnique Internal.ite Internal.ithe Internal.app Internal.lam
  Internal.bcases Internal.bnot

end Blackwell
