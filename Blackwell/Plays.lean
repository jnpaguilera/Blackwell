import Blackwell.Games

/-!
# Plays that follow a rule, and extensions of finite sequences

`follow g` is the play with `x(n) = g(x ↾ n)`, and `pad s` extends a finite sequence by a fixed
default value. Both are internal in all their arguments.
-/

universe u v w

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : Type v} [ICode V X] {Y : Type w} [ICode V Y] {α : Type*} [ICode V α]

/-- The play in which every move is given by the rule `g`. -/
noncomputable def follow (g : IFun V (Str V X) X) : Seq V X :=
  ⟨fun n => g (nrec Str.nil ⟨fun p => p.2 ⌢ g p.2, by internal⟩ n), by internal⟩

lemma Internal.follow {g : α → IFun V (Str V X) X} (hg : Internal V g) :
    Internal V fun x => follow (g x) := by unfold Blackwell.follow; internal

attribute [internal] Internal.follow

lemma follow_apply (g : IFun V (Str V X) X) (n : N V) : follow g n = g (res (follow g) n) := by
  have : res (follow g) n = nrec Str.nil ⟨fun p => p.2 ⌢ g p.2, by internal⟩ n := by
    induction n using N.ind with
    | hP => internal
    | zero => rw [res_zero, nrec_zero]
    | succ n ih => rw [res_succ, ih, ← N.succ_eq, nrec_succ]; rfl
  rw [this]; rfl

variable [Inhabited X]

open Classical in
/-- The infinite sequence that begins with `s` and continues with a default value. -/
noncomputable def pad (s : Str V X) : Seq V X :=
  srec default ⟨fun p => ⟨fun i => if i = p.1.1.len then p.1.2 else p.2 i, by internal⟩,
    by internal⟩ s

lemma Internal.pad {f : α → Str V X} (hf : Internal V f) : Internal V fun x => pad (f x) := by
  unfold Blackwell.pad; internal

attribute [internal] Internal.pad

open Classical in
lemma pad_snoc (s : Str V X) (a : X) (i : N V) :
    pad (s ⌢ a) i = if i = s.len then a else pad s i := by
  unfold pad; rw [srec_snoc]; rfl

@[simp] lemma res_pad (s : Str V X) : res (pad s) s.len = s := by
  induction s using Str.ind with
  | hP => internal
  | nil => simp
  | snoc s a ih =>
    have h : res (pad (s ⌢ a)) s.len = res (pad s) s.len := res_congr fun m hm => by
      rw [pad_snoc, ite_eq_right hm.ne]
    rw [Str.len_snoc, res_succ, h, ih, pad_snoc, ite_eq_left rfl]

/-- `pad (x ↾ n)` agrees with `x` below `n`. -/
lemma pad_res {x : Seq V X} {n i : N V} (hi : i < n) : pad (res x n) i = x i := by
  have h := res_pad (res x n)
  rw [len_res] at h
  exact res_inj h i hi

omit [Inhabited X] in
/-- Whose turn it is depends on the length only. -/
lemma turn_eq_of_len {s : Str V X} {t : Str V Y} (h : s.len = t.len) : turn s = turn t := by
  induction s using Str.ind generalizing t with
  | hP => internal
  | nil =>
    rw [Str.len_nil] at h
    rw [Str.eq_nil_of_len h.symm, turn_nil, turn_nil]
  | snoc s a ih =>
    rw [Str.len_snoc] at h
    obtain ⟨t', b, ht, rfl⟩ := Str.exists_snoc h.symm
    rw [turn_snoc, turn_snoc, ih ht.symm]

end Blackwell
