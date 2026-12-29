import Blackwell.Plays
import Blackwell.Statement
import Blackwell.ToFoundation

/-!
# Dictionary between the definitions and the coded types

Let `M` be a model of ZF. The notions of `Blackwell.Internal` are compared with the operations of
the Foundation library in `M`, and then with coded types: the elements of a set `X` of `M` form a
coded type `El X`, functions of `M` between two such sets are the internal functions, and similarly
for products, finite sequences and plays.
-/

universe u v w

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Blackwell.ToFoundation

set_option linter.unusedSectionVars false

variable {M : Type u} [setLang.Structure M]

lemma mem_iff_mem {x y : M} : x ε y ↔ x ∈ y := Iff.rfl

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Foundation's operations -/

lemma isEmp_iff {e : M} : IsEmp e ↔ e = ∅ := by
  simp [IsEmp, mem_iff_mem, mem_ext_iff]

lemma isSucc_iff {s n : M} : IsSucc s n ↔ s = succ n := by
  simp [IsSucc, mem_iff_mem, mem_ext_iff, mem_succ_iff, or_comm]

lemma isUPair_iff {u a b : M} : IsUPair u a b ↔ u = {a, b} := by
  simp [IsUPair, mem_iff_mem, mem_ext_iff (x := u)]

lemma isOPair_iff {p a b : M} : IsOPair p a b ↔ p = ⟨a, b⟩ₖ := by
  simp [IsOPair, isUPair_iff, kpair]

lemma isProd_iff {P X Y : M} : IsProd P X Y ↔ P = X ×ˢ Y := by
  rw [mem_ext_iff]
  refine forall_congr' fun p => iff_congr Iff.rfl ?_
  simp only [mem_prod_iff, mem_iff_mem, isOPair_iff]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩; exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, y, hx, hy, h⟩

lemma app_iff {f x y : M} : App f x y ↔ ⟨x, y⟩ₖ ∈ f := by
  simp [App, isOPair_iff, mem_iff_mem]

lemma app₂_iff {f x y z : M} : App₂ f x y z ↔ ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ f := by
  simp [App₂, isOPair_iff, app_iff]

lemma isFunc_iff {f X Y : M} : IsFunc f X Y ↔ f ∈ Y ^ X := by
  simp only [IsFunc, app_iff, isOPair_iff, mem_iff_mem, mem_function_iff, subset_def,
    mem_prod_iff]
  refine and_congr_left' (forall₂_congr fun p _ => ?_)
  constructor
  · rintro ⟨x, y, hx, hy, h⟩; exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, y, hx, hy, h⟩

lemma isInductive_iff {w : M} : IsInductive w ↔ SetTheory.IsInductive w := by
  simp [IsInductive, SetTheory.IsInductive, isEmp_iff, isSucc_iff, mem_iff_mem]

lemma isOmega_iff {w : M} : IsOmega w ↔ w = ω := by
  simp only [IsOmega, isInductive_iff]
  constructor
  · rintro ⟨hw, h⟩
    exact subset_antisymm (h _ ω_isInductive) hw.ω_subset
  · rintro rfl
    exact ⟨ω_isInductive, fun v hv => hv.ω_subset⟩

lemma isPlay_iff {p X : M} : IsPlay p X ↔ p ∈ X ^ (ω : M) := by
  simp [IsPlay, isOmega_iff, isFunc_iff]

lemma isRestr_iff {s p n : M} : IsRestr s p n ↔ s = p ↾ n := by
  rw [mem_ext_iff]
  refine forall_congr' fun q => iff_congr Iff.rfl ?_
  simp only [mem_iff_mem, isOPair_iff, mem_restrict_iff]
  exact and_congr_right' (exists_congr fun k => exists_and_left)

lemma isFinSeqs_iff {S X : M} : IsFinSeqs S X ↔ S = finSeq X := by
  simp only [IsFinSeqs, isOmega_iff, isFunc_iff, mem_iff_mem]
  rw [mem_ext_iff]
  constructor
  · rintro ⟨w, rfl, h⟩ s; rw [h, mem_finSeq_iff]
  · intro h; exact ⟨ω, rfl, fun s => by rw [h, mem_finSeq_iff]⟩

lemma isStrategy_iff {σ X : M} : IsStrategy σ X ↔ σ ∈ X ^ finSeq X := by
  have : IsStrategy σ X ↔ ∃ S, IsFinSeqs S X ∧ IsFunc σ S X := by
    simp only [IsStrategy, IsFinSeqs]
    exact exists_congr fun S => ⟨fun ⟨w, h₁, h₂, h₃⟩ => ⟨⟨w, h₁, h₂⟩, h₃⟩,
      fun ⟨⟨w, h₁, h₂⟩, h₃⟩ => ⟨w, h₁, h₂, h₃⟩⟩
  simp [this, isFinSeqs_iff, isFunc_iff]

/-! ### Elements of a set as a coded type -/

/-- The elements of a set `X` of `M`. -/
def El (X : M) : Type u := {x : M // x ∈ X}

noncomputable instance (X : M) : ICode M (El X) where
  carrier := X
  code := Subtype.val
  code_inj := Subtype.ext
  mem_carrier x := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩

section
variable {α : Type v} {β : Type w} [ICode M α] [ICode M β]

local notation "C" => ICode.carrier (V := M)
local notation "c" => ICode.code (V := M)

/-- The functions of `M` between two sets of codes are the codes of internal functions. -/
lemma isFunc_iff_code {f : M} : IsFunc f (C α) (C β) ↔ ∃ F : IFun M α β, c F = f :=
  isFunc_iff.trans (ICode.mem_carrier (α := IFun M α β) f)

lemma isFunc_code (F : IFun M α β) : IsFunc (c F) (C α) (C β) := isFunc_iff_code.2 ⟨F, rfl⟩

lemma app_code {F : IFun M α β} {a : α} {b : β} : App (c F) (c a) (c b) ↔ b = F a :=
  app_iff.trans mem_code_ifun

/-- Values of a function of `M`, without assuming that the arguments are codes. -/
lemma app_code_iff {F : IFun M α β} {x y : M} : App (c F) x y ↔ ∃ a, x = c a ∧ y = c (F a) := by
  constructor
  · intro h
    have hF : c F ∈ (C β : M) ^ (C α : M) := code_mem F
    obtain ⟨h₁, h₂⟩ := mem_of_mem_functions hF (app_iff.1 h)
    obtain ⟨a, rfl⟩ := exists_code h₁
    obtain ⟨b, rfl⟩ := exists_code h₂
    exact ⟨a, rfl, by rw [app_code.1 h]⟩
  · rintro ⟨a, rfl, rfl⟩; exact app_code.2 rfl

lemma carrier_N : (C (N M) : M) = ω := rfl

lemma carrier_seq : (C (Seq M α) : M) = C α ^ (ω : M) := rfl

lemma isPlay_iff_code {p : M} : IsPlay p (C α) ↔ ∃ z : Seq M α, c z = p :=
  isPlay_iff.trans (ICode.mem_carrier (α := Seq M α) p)

lemma isRestr_code {x : Seq M α} {n : N M} {s : M} : IsRestr s (c x) (c n) ↔ s = c (res x n) := by
  rw [isRestr_iff, code_res]

/-- The subset of `C α` defined by an internal property. -/
lemma exists_codeSet (P : IFun M α Prop) : ∃ S : M, ∀ x, x ε S ↔ ∃ a, x = c a ∧ P a := by
  obtain ⟨S, hS⟩ := internal_prop_iff.1 P.internal
  refine ⟨{x ∈ C α ; x ∈ S}, fun x => ?_⟩
  rw [mem_iff_mem, mem_sep_iff]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨a, rfl⟩ := exists_code h
    exact ⟨a, rfl, (hS a).1 h'⟩
  · rintro ⟨a, rfl, h⟩
    exact ⟨code_mem a, (hS a).2 h⟩

/-- The internal property given by a set of `M`. -/
def memSet (α : Type v) [ICode M α] (S : M) : IFun M α Prop :=
  ⟨fun a => c a ∈ S, internal_prop_iff.2 ⟨S, fun _ => Iff.rfl⟩⟩

@[simp] lemma memSet_apply (S : M) (a : α) : memSet α S a ↔ c a ∈ S := Iff.rfl

end

end Blackwell
