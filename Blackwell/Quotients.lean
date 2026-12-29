import Blackwell.Coded

/-!
# Quotients of coded types

Let `α` be a coded type and suppose that every element of a Lean type `Q` is represented by some
elements of `α`, and that no element of `α` represents two elements of `Q`. If the relation "`a` and
`b` represent the same element" is internal, then `Q` is a coded type as well: the code of `x` is
the set of the codes of all representatives of `x`. This is the usual construction of a quotient in
ZF. A code is an entire equivalence class, so no representatives are chosen in `V`.
-/

universe u v w

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {α : Type v} [ICode V α] {Q : Type w}

local notation "C" => ICode.carrier (V := V)
local notation "c" => ICode.code (V := V)

/-- Two sets of codes with the same elements are equal. -/
lemma power_carrier_ext {z w : V} (hz : z ∈ ℘ (C α)) (hw : w ∈ ℘ (C α))
    (h : ∀ a : α, c a ∈ z ↔ c a ∈ w) : z = w := by
  rw [mem_power_iff] at hz hw
  refine mem_ext_iff.2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_code (hz _ hy)
    exact (h a).1 hy
  · obtain ⟨a, rfl⟩ := exists_code (hw _ hy)
    exact (h a).2 hy

/-- The set of the codes of the representatives of `x` is an element of `V`. -/
lemma exists_class {E : α → Q → Prop} (h₁ : ∀ x, ∃ a, E a x)
    (h₂ : ∀ {a x y}, E a x → E a y → x = y)
    (h₃ : Internal V fun p : α × α => ∃ x, E p.1 x ∧ E p.2 x) (x : Q) :
    ∃ z ∈ ℘ (C α), ∀ a, c a ∈ z ↔ E a x := by
  obtain ⟨S, hS⟩ := internal_prop_iff.1 h₃
  obtain ⟨a, ha⟩ := h₁ x
  refine ⟨{y ∈ C α ; ⟨c a, y⟩ₖ ∈ S}, by simp, fun b => ?_⟩
  simp only [mem_sep_iff, code_mem, true_and]
  refine (hS (a, b)).trans ⟨fun ⟨y, hy, hb⟩ => h₂ ha hy ▸ hb, fun hb => ⟨x, ha, hb⟩⟩

/-- A type whose elements are represented by elements of a coded type is a coded type, if the
relation "represent the same element" is internal. The relation "`a` represents `x`" is then
internal. -/
theorem exists_quotient_code (E : α → Q → Prop) (h₁ : ∀ x, ∃ a, E a x)
    (h₂ : ∀ {a x y}, E a x → E a y → x = y)
    (h₃ : Internal V fun p : α × α => ∃ x, E p.1 x ∧ E p.2 x) :
    ∃ _ : ICode V Q, Internal V fun p : α × Q => E p.1 p.2 := by
  choose k hk hk' using exists_class h₁ h₂ h₃
  obtain ⟨S, hS⟩ := internal_prop_iff.1 h₃
  have hS' : ∀ a b, ⟨c a, c b⟩ₖ ∈ S ↔ ∃ x, E a x ∧ E b x := fun a b => hS (a, b)
  let i : ICode V Q :=
    { carrier := {z ∈ ℘ (C α) ; ∃ a ∈ C α, a ∈ z ∧ ∀ b ∈ C α, b ∈ z ↔ ⟨a, b⟩ₖ ∈ S}
      code := k
      code_inj := fun {x y} h => by
        obtain ⟨a, ha⟩ := h₁ x
        exact h₂ ha ((hk' y a).1 (h ▸ (hk' x a).2 ha))
      mem_carrier := fun z => by
        rw [mem_sep_iff, exists_carrier]
        simp only [forall_carrier (α := α), hS']
        constructor
        · rintro ⟨hz, a, ha, h⟩
          obtain ⟨x, hx, -⟩ := (h a).1 ha
          refine ⟨x, power_carrier_ext (hk x) hz fun b => ?_⟩
          rw [hk', h]
          exact ⟨fun hb => ⟨x, hx, hb⟩, fun ⟨y, hy, hb⟩ => h₂ hx hy ▸ hb⟩
        · rintro ⟨x, rfl⟩
          obtain ⟨a, ha⟩ := h₁ x
          refine ⟨hk x, a, (hk' x a).2 ha, fun b => ?_⟩
          rw [hk']
          exact ⟨fun hb => ⟨x, ha, hb⟩, fun ⟨y, hy, hb⟩ => h₂ ha hy ▸ hb⟩ }
  refine ⟨i, .prop_of_definable (fun p => ∃ x y, p = ⟨x, y⟩ₖ ∧ x ∈ y) (by definability) ?_⟩
  rintro ⟨a, x⟩
  simp only [code_pair, kpair_iff]
  exact ⟨by rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact (hk' x a).1 h,
    fun h => ⟨_, _, ⟨rfl, rfl⟩, (hk' x a).2 h⟩⟩

end Blackwell
