import Blackwell.Coded

/-!
# The natural numbers of a model

`N V` is the type of elements of the `ω` of `V`, which may be nonstandard. Induction holds for
internal properties, and functions can be defined by recursion from internal data. Addition and
multiplication are defined by recursion in `V`, the order by `a ≤ b ↔ ∃ d, b = a + d`, and `N V` is
shown to be an ordered semiring.
-/

universe u v v₁ v₂ v₃

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The natural numbers of `V`. -/
def N : Type u := {x : V // x ∈ (ω : V)}

noncomputable instance : ICode V (N V) where
  carrier := ω
  code := Subtype.val
  code_inj := Subtype.ext
  mem_carrier x := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩

variable {V}

set_option linter.unusedSectionVars false

namespace N

noncomputable instance : Zero (N V) := ⟨⟨∅, empty_mem_ω⟩⟩

/-- The successor. -/
noncomputable def succ (n : N V) : N V := ⟨SetTheory.succ n.1, ω_succ_closed n.2⟩

noncomputable instance : One (N V) := ⟨succ 0⟩

noncomputable instance : Inhabited (N V) := ⟨0⟩

lemma code_zero : ICode.code (V := V) (0 : N V) = ∅ := rfl

lemma code_succ (n : N V) : ICode.code (V := V) n.succ = SetTheory.succ (ICode.code n) := rfl

lemma succ_ne_zero (n : N V) : n.succ ≠ 0 := fun h => by
  have h' : SetTheory.succ n.1 = ∅ := congrArg Subtype.val h
  exact not_mem_empty (h' ▸ mem_succ_self n.1)

lemma succ_inj {m n : N V} (h : m.succ = n.succ) : m = n :=
  Subtype.ext (SetTheory.succ_inj.1 (congrArg Subtype.val h))

/-- Induction on the natural numbers of `V`, for internal properties. -/
@[elab_as_elim]
theorem induction {P : N V → Prop} (hP : Internal V P) (zero : P 0) (succ : ∀ n, P n → P n.succ)
    (n : N V) : P n := by
  obtain ⟨S, hS⟩ := internal_prop_iff.1 hP
  have h := naturalNumber_induction (V := V) (fun x => x ∈ S) (by definability)
    ((hS 0).2 zero) (fun x hx h => (hS (N.succ ⟨x, hx⟩)).2 (succ _ ((hS ⟨x, hx⟩).1 h)))
  exact (hS n).1 (h n.1 n.2)

end N

lemma Internal.succ {α : Type v} [ICode V α] {f : α → N V} (hf : Internal V f) :
    Internal V fun x => (f x).succ := by
  have : Internal V fun n : N V => n.succ :=
    .of_definable (fun x y => y = SetTheory.succ x) (by definability) fun a b =>
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact this.comp hf

attribute [internal] Internal.succ

/-! ### Recursion -/

section recursion

variable {α : Type v} {β : Type v₁} [ICode V α] [ICode V β] [Inhabited β]

/-- `(n, b)` lies in every set that contains `(0, a)` and is closed under the recursion step. -/
def RecGraph (a : β) (F : IFun V (N V × β) β) (n : N V) (b : β) : Prop :=
  ∀ S : IFun V (N V × β) Prop, S (0, a) → (∀ m c, S (m, c) → S (m.succ, F (m, c))) → S (n, b)

lemma RecGraph.internal {γ : Type v₂} [ICode V γ] {a : γ → β} {F : γ → IFun V (N V × β) β}
    {n : γ → N V} {b : γ → β} (ha : Internal V a) (hF : Internal V F) (hn : Internal V n)
    (hb : Internal V b) : Internal V fun x => RecGraph (a x) (F x) (n x) (b x) := by
  unfold RecGraph
  internal

variable {a : β} {F : IFun V (N V × β) β}

lemma RecGraph.zero : RecGraph a F 0 a := fun _ h _ => h

lemma RecGraph.succ {n : N V} {b : β} (h : RecGraph a F n b) :
    RecGraph a F n.succ (F (n, b)) := fun S h₀ h₁ => h₁ _ _ (h S h₀ h₁)

lemma RecGraph.existsUnique (a : β) (F : IFun V (N V × β) β) (n : N V) :
    ∃! b, RecGraph a F n b := by
  have hG : Internal V fun p : N V × β => RecGraph a F p.1 p.2 :=
    RecGraph.internal (.const _) (.const _) (by internal) (by internal)
  induction n using N.induction with
  | hP => exact Internal.existsUnique hG
  | zero =>
    refine ⟨a, .zero, fun b hb => ?_⟩
    refine (hb ⟨fun p => RecGraph a F p.1 p.2 ∧ (p.1 = 0 → p.2 = a), by internal⟩
      ⟨.zero, fun _ => rfl⟩ fun m c h => ⟨h.1.succ, fun h' => ?_⟩).2 rfl
    exact absurd h' m.succ_ne_zero
  | succ n ih =>
    obtain ⟨b, hb, hu⟩ := ih
    refine ⟨_, hb.succ, fun c hc => ?_⟩
    refine (hc ⟨fun p => RecGraph a F p.1 p.2 ∧ (p.1 = n.succ → p.2 = F (n, b)), by internal⟩
      ⟨.zero, fun h => absurd h.symm n.succ_ne_zero⟩ fun m c h => ⟨h.1.succ, fun h' => ?_⟩).2 rfl
    obtain rfl := N.succ_inj h'
    exact congrArg (fun d => F (m, d)) (hu _ h.1)

/-- The function with value `a` at `0` and value `F(n, r(n))` at `n + 1`, evaluated at `n`. -/
noncomputable def nrec (a : β) (F : IFun V (N V × β) β) (n : N V) : β := ithe (RecGraph a F n)

lemma nrec_spec (n : N V) : RecGraph a F n (nrec a F n) :=
  ithe_spec (RecGraph.existsUnique a F n)

@[simp] lemma nrec_zero : nrec a F 0 = a :=
  (RecGraph.existsUnique a F 0).unique (nrec_spec 0) .zero

@[simp] lemma nrec_succ (n : N V) : nrec a F n.succ = F (n, nrec a F n) :=
  (RecGraph.existsUnique a F n.succ).unique (nrec_spec _) (nrec_spec n).succ

lemma Internal.nrec {γ : Type v₂} [ICode V γ] {a : γ → β} {F : γ → IFun V (N V × β) β}
    {n : γ → N V} (ha : Internal V a) (hF : Internal V F) (hn : Internal V n) :
    Internal V fun x => nrec (a x) (F x) (n x) := by
  refine Internal.ithe (P := fun x => RecGraph (a x) (F x) (n x)) ?_
  exact RecGraph.internal (by internal) (by internal) (by internal) (by internal)

end recursion

attribute [internal] Internal.nrec

/-! ### Arithmetic -/

namespace N

variable {α : Type v} [ICode V α]

noncomputable instance : Add (N V) := ⟨fun a b => nrec a ⟨fun p => p.2.succ, by internal⟩ b⟩

lemma _root_.Blackwell.Internal.nadd {f g : α → N V} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f x + g x :=
  Internal.nrec hf (.const _) hg

attribute [internal] Internal.nadd

noncomputable instance : Mul (N V) := ⟨fun a b => nrec 0 ⟨fun p => p.2 + a, by internal⟩ b⟩

lemma _root_.Blackwell.Internal.nmul {f g : α → N V} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f x * g x :=
  Internal.nrec (.const _) (by internal) hg

attribute [internal] Internal.nmul

protected lemma add_zero (a : N V) : a + 0 = a := nrec_zero

lemma add_succ (a b : N V) : a + b.succ = (a + b).succ := nrec_succ b

protected lemma mul_zero (a : N V) : a * 0 = 0 := nrec_zero

lemma mul_succ (a b : N V) : a * b.succ = a * b + a := nrec_succ b

protected lemma zero_add (a : N V) : 0 + a = a := by
  induction a using N.induction with
  | hP => internal
  | zero => exact N.add_zero 0
  | succ n ih => rw [add_succ, ih]

lemma succ_add (a b : N V) : a.succ + b = (a + b).succ := by
  induction b using N.induction with
  | hP => internal
  | zero => simp only [N.add_zero]
  | succ n ih => rw [add_succ, ih, add_succ]

protected lemma add_comm (a b : N V) : a + b = b + a := by
  induction b using N.induction with
  | hP => internal
  | zero => rw [N.add_zero, N.zero_add]
  | succ n ih => rw [add_succ, ih, succ_add]

protected lemma add_assoc (a b d : N V) : a + b + d = a + (b + d) := by
  induction d using N.induction with
  | hP => internal
  | zero => simp only [N.add_zero]
  | succ n ih => rw [add_succ, ih, add_succ, add_succ]

protected lemma zero_mul (a : N V) : 0 * a = 0 := by
  induction a using N.induction with
  | hP => internal
  | zero => exact N.mul_zero 0
  | succ n ih => rw [mul_succ, ih, N.add_zero]

lemma succ_mul (a b : N V) : a.succ * b = a * b + b := by
  induction b using N.induction with
  | hP => internal
  | zero => simp only [N.mul_zero, N.add_zero]
  | succ n ih =>
    rw [mul_succ, ih, mul_succ, add_succ, add_succ, N.add_assoc, N.add_comm n a, ← N.add_assoc]

protected lemma mul_comm (a b : N V) : a * b = b * a := by
  induction b using N.induction with
  | hP => internal
  | zero => rw [N.mul_zero, N.zero_mul]
  | succ n ih => rw [mul_succ, ih, succ_mul]

protected lemma mul_add (a b d : N V) : a * (b + d) = a * b + a * d := by
  induction d using N.induction with
  | hP => internal
  | zero => simp only [N.mul_zero, N.add_zero]
  | succ n ih => rw [add_succ, mul_succ, ih, mul_succ, N.add_assoc]

protected lemma mul_assoc (a b d : N V) : a * b * d = a * (b * d) := by
  induction d using N.induction with
  | hP => internal
  | zero => simp only [N.mul_zero]
  | succ n ih => rw [mul_succ, ih, mul_succ, N.mul_add]

lemma succ_zero : (0 : N V).succ = 1 := rfl

protected lemma mul_one (a : N V) : a * 1 = a := by
  rw [← succ_zero, mul_succ, N.mul_zero, N.zero_add]

noncomputable instance : CommSemiring (N V) where
  add_assoc := N.add_assoc
  zero_add := N.zero_add
  add_zero := N.add_zero
  add_comm := N.add_comm
  left_distrib := N.mul_add
  right_distrib a b d := by rw [N.mul_comm, N.mul_add, N.mul_comm d a, N.mul_comm d b]
  zero_mul := N.zero_mul
  mul_zero := N.mul_zero
  mul_assoc := N.mul_assoc
  one_mul a := by rw [N.mul_comm, N.mul_one]
  mul_one := N.mul_one
  mul_comm := N.mul_comm
  nsmul := nsmulRec
  npow := npowRec

lemma succ_eq (n : N V) : n.succ = n + 1 := by rw [← succ_zero, add_succ, N.add_zero]

/-- Induction with `n + 1` in place of `n.succ`. -/
@[elab_as_elim]
theorem ind {P : N V → Prop} (hP : Internal V P) (zero : P 0) (succ : ∀ n, P n → P (n + 1))
    (n : N V) : P n :=
  N.induction hP zero (fun n h => succ_eq n ▸ succ n h) n

lemma add_one_ne_zero' (n : N V) : n + 1 ≠ 0 := succ_eq n ▸ n.succ_ne_zero

lemma add_one_inj' {m n : N V} (h : m + 1 = n + 1) : m = n := by
  rw [← succ_eq, ← succ_eq] at h; exact succ_inj h

lemma eq_zero_or_succ (n : N V) : n = 0 ∨ ∃ m, n = m + 1 := by
  induction n using N.ind with
  | hP => internal
  | zero => exact .inl rfl
  | succ n _ => exact .inr ⟨n, rfl⟩

protected lemma add_right_cancel' {a b d : N V} (h : a + d = b + d) : a = b := by
  induction d using N.ind with
  | hP => internal
  | zero => simpa using h
  | succ n ih => exact ih (add_one_inj' (by simpa only [add_assoc] using h))

protected lemma eq_zero_of_add {a b : N V} (h : a + b = 0) : a = 0 := by
  rcases eq_zero_or_succ a with h' | ⟨m, rfl⟩
  · exact h'
  · rw [add_right_comm] at h; exact absurd h (add_one_ne_zero' _)

noncomputable instance : LE (N V) := ⟨fun a b => ∃ d, b = a + d⟩

lemma le_def {a b : N V} : a ≤ b ↔ ∃ d, b = a + d := Iff.rfl

lemma _root_.Blackwell.Internal.nle {f g : α → N V} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f x ≤ g x := by
  simp only [le_def]; internal

attribute [internal] Internal.nle

protected lemma le_total' (a b : N V) : a ≤ b ∨ b ≤ a := by
  induction b using N.ind with
  | hP => internal
  | zero => exact .inr ⟨a, by simp⟩
  | succ n ih =>
    rcases ih with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · exact .inl ⟨d + 1, by rw [add_assoc]⟩
    · rcases eq_zero_or_succ d with rfl | ⟨e, rfl⟩
      · exact .inl ⟨1, by simp⟩
      · exact .inr ⟨e, by rw [add_assoc, add_comm 1 e]⟩

protected lemma le_antisymm' {a b : N V} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  obtain ⟨d, rfl⟩ := h₁
  obtain ⟨e, he⟩ := h₂
  have : d + e = 0 := N.add_right_cancel' (d := a) (by rw [zero_add, add_comm, ← add_assoc, ← he])
  rw [N.eq_zero_of_add this, add_zero]

open Classical in
noncomputable instance : LinearOrder (N V) where
  le_refl a := ⟨0, by simp⟩
  le_trans := by rintro a b d ⟨e, rfl⟩ ⟨f, rfl⟩; exact ⟨e + f, by rw [add_assoc]⟩
  le_antisymm _ _ := N.le_antisymm'
  le_total := N.le_total'
  toDecidableLE := Classical.decRel _

lemma _root_.Blackwell.Internal.nlt {f g : α → N V} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f x < g x := by
  simp only [← not_le]; internal

attribute [internal] Internal.nlt

lemma lt_add_one' (n : N V) : n < n + 1 := by
  refine lt_of_le_of_ne ⟨1, rfl⟩ fun h => ?_
  have : (0 : N V) = 1 := N.add_right_cancel' (d := n) (by rw [zero_add, add_comm]; exact h)
  exact succ_ne_zero 0 this.symm

lemma lt_iff_add_one_le {a b : N V} : a < b ↔ a + 1 ≤ b := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := h.le
    rcases eq_zero_or_succ d with rfl | ⟨e, rfl⟩
    · simp at h
    · exact ⟨e, by rw [add_assoc, add_comm 1 e]⟩
  · exact fun h => (lt_add_one' a).trans_le h

lemma lt_add_one_iff' {a b : N V} : a < b + 1 ↔ a ≤ b := by
  rw [← not_le, ← lt_iff_add_one_le, not_lt]

instance : IsOrderedCancelAddMonoid (N V) where
  add_le_add_left := by rintro _ _ ⟨e, rfl⟩ _; exact ⟨e, by rw [add_right_comm]⟩
  le_of_add_le_add_left := by
    rintro a b d ⟨e, h⟩
    refine ⟨e, N.add_right_cancel' (d := a) ?_⟩
    rw [add_comm d, h, add_assoc, add_comm]

lemma mul_lt_mul' {a b d : N V} (h : a < b) (hd : 0 < d) : d * a < d * b := by
  obtain ⟨e, rfl⟩ := lt_iff_add_one_le.1 h
  rw [mul_add, mul_add, mul_one, add_assoc]
  exact lt_add_of_pos_right _ (hd.trans_le ⟨_, rfl⟩)

instance : IsStrictOrderedRing (N V) where
  zero_le_one := ⟨1, by rw [zero_add]⟩
  exists_pair_ne := ⟨0, 1, fun h => succ_ne_zero 0 h.symm⟩
  mul_lt_mul_of_pos_left _ ha _ _ h := mul_lt_mul' h ha
  mul_lt_mul_of_pos_right _ ha b d h := by
    rw [mul_comm b, mul_comm d]; exact mul_lt_mul' h ha

instance : CanonicallyOrderedAdd (N V) where
  exists_add_of_le h := h
  le_add_self _ b := ⟨b, add_comm _ _⟩
  le_self_add _ b := ⟨b, rfl⟩

/-- Every internal property that holds for some number holds for a least one. -/
theorem exists_least {P : N V → Prop} (hP : Internal V P) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  by_contra hc
  push Not at hc
  have : ∀ n : N V, ∀ m < n, ¬ P m := fun n => by
    induction n using N.ind with
    | hP => internal
    | zero => exact fun m hm => absurd hm (not_lt.2 (zero_le))
    | succ n ih =>
      intro m hm hPm
      obtain ⟨k, hk, hk'⟩ := hc m hPm
      exact ih k (hk.trans_le (lt_add_one_iff'.1 hm)) hk'
  obtain ⟨n, hn⟩ := h
  exact this (n + 1) n (lt_add_one' n) hn

/-- The least number with the property `P`, if there is one; otherwise `0`. -/
noncomputable def least (P : N V → Prop) : N V := ithe fun n => P n ∧ ∀ m < n, ¬ P m

lemma least_spec {P : N V → Prop} (hP : Internal V P) (h : ∃ n, P n) :
    P (least P) ∧ ∀ m < least P, ¬ P m := by
  refine ithe_spec (P := fun n => P n ∧ ∀ m < n, ¬ P m) ?_
  obtain ⟨n, hn, hn'⟩ := exists_least hP h
  refine ⟨n, ⟨hn, hn'⟩, fun m hm => ?_⟩
  rcases lt_trichotomy m n with h | h | h
  · exact absurd hm.1 (hn' m h)
  · exact h
  · exact absurd hn (hm.2 n h)

lemma _root_.Blackwell.Internal.least {P : α → N V → Prop}
    (hP : Internal V fun p : α × N V => P p.1 p.2) : Internal V fun x => least (P x) := by
  unfold N.least; internal

attribute [internal] Internal.least

/-- Induction with all smaller numbers as hypothesis. -/
theorem strong_ind {P : N V → Prop} (hP : Internal V P) (h : ∀ n, (∀ m < n, P m) → P n)
    (n : N V) : P n := by
  by_contra hn
  obtain ⟨k, hk, hk'⟩ := exists_least (P := fun n => ¬ P n) hP.not ⟨n, hn⟩
  exact hk (h k fun m hm => not_not.1 (hk' m hm))

lemma le_induction' {P : N V → Prop} (hP : Internal V P) {m : N V} (base : P m)
    (succ : ∀ n, m ≤ n → P n → P (n + 1)) : ∀ n, m ≤ n → P n := by
  rintro _ ⟨d, rfl⟩
  induction d using N.ind with
  | hP => internal
  | zero => simpa using base
  | succ d ih => rw [← add_assoc]; exact succ _ ⟨d, rfl⟩ ih

/-- In the model, `m < n` means `m ∈ n`. -/
lemma code_mem_code {m n : N V} : ICode.code (V := V) m ∈ ICode.code (V := V) n ↔ m < n := by
  have key : ∀ n : N V, ∀ m : N V, ICode.code (V := V) m ∈ ICode.code (V := V) n ↔ m < n := by
    intro n
    have hint : Internal V fun p : N V × N V =>
        ICode.code (V := V) p.2 ∈ ICode.code (V := V) p.1 := by
      refine .prop_of_definable (fun p => ∃ x y, p = ⟨x, y⟩ₖ ∧ y ∈ x) (by definability) ?_
      rintro ⟨a, b⟩
      simp [code_pair]
    induction n using N.ind with
    | hP =>
      refine Internal.forall (P := fun (n : N V) (m : N V) =>
        ICode.code (V := V) m ∈ ICode.code (V := V) n ↔ m < n) ?_
      internal
    | zero => intro m; simp [code_zero, not_lt.2 zero_le]
    | succ n ih =>
      intro m
      rw [← succ_eq, code_succ, SetTheory.mem_succ_iff, ih, code_eq_iff, succ_eq, lt_add_one_iff',
        le_iff_eq_or_lt]
  exact key n m

end N

end Blackwell
