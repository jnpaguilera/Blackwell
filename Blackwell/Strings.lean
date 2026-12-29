import Blackwell.Omega

/-!
# Finite sequences in a model

`Str V α` is the type of finite sequences of elements of a coded type `α`, where the length is a
natural number of `V`. Sequences grow at the end: `s ⌢ a`. An element of `Str V α` is, as an element
of `V`, a function whose domain is a natural number.
-/

universe u v v₁ v₂ v₃

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

set_option linter.unusedSectionVars false

variable {V} in
/-- `X^{<ω}`: the set of finite sequences of elements of `X`. -/
noncomputable def finSeq (X : V) : V := {s ∈ ℘ ((ω : V) ×ˢ X) ; ∃ n ∈ (ω : V), s ∈ X ^ n}

variable {V} in
lemma mem_finSeq_iff {s X : V} : s ∈ finSeq X ↔ ∃ n ∈ (ω : V), s ∈ X ^ n := by
  simp only [finSeq, mem_sep_iff, mem_power_iff, and_iff_right_iff_imp]
  rintro ⟨n, hn, hs⟩ p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hs p hp)
  refine kpair_mem_iff.2 ⟨?_, hy⟩
  -- elements of a natural number are natural numbers
  have : ∀ n ∈ (ω : V), n ⊆ (ω : V) := by
    apply naturalNumber_induction
    · definability
    · simp [zero_def]
    · intro n hn ih k hk
      rcases mem_succ_iff.1 hk with rfl | hk
      · exact hn
      · exact ih k hk
  exact this n hn x hx

/-- Finite sequences of elements of `α`. -/
def Str (α : Type v) [ICode V α] : Type u := {s : V // s ∈ finSeq (ICode.carrier (V := V) α)}

variable (α : Type v) [ICode V α]

noncomputable instance : ICode V (Str V α) where
  carrier := finSeq (ICode.carrier (V := V) α)
  code := Subtype.val
  code_inj := Subtype.ext
  mem_carrier x := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩

variable {V α}

local notation "c" => ICode.code (V := V)

/-- Appending one value to a function whose domain is `n`. -/
lemma insert_mem_function {X n s y : V} (hs : s ∈ X ^ n) (hy : y ∈ X) :
    insert ⟨n, y⟩ₖ s ∈ X ^ succ n := by
  have hn : ∀ z, ⟨n, z⟩ₖ ∉ s := fun z h => mem_irrefl n (mem_of_mem_functions hs h).1
  refine mem_function.intro ?_ fun k hk => ?_
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · simp [hy]
    · exact prod_subset_prod_of_subset (by simp) (subset_refl X) p
        (subset_prod_of_mem_function hs p hp)
  · rcases mem_succ_iff.1 hk with rfl | hk
    · exact ⟨y, by simp, fun z hz => by simpa [hn] using hz⟩
    · obtain ⟨z, hz, huniq⟩ := exists_unique_of_mem_function hs k hk
      have hkn : k ≠ n := ne_of_mem hk
      exact ⟨z, by simp [hz], fun z' hz' => huniq z' (by simpa [hkn] using hz')⟩

namespace Str

/-- The length of a finite sequence. -/
noncomputable def len (s : Str V α) : N V := ⟨domain s.1, by
  obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 s.2
  rwa [domain_eq_of_mem_function hs]⟩

lemma mem_function (s : Str V α) : s.1 ∈ ICode.carrier (V := V) α ^ domain s.1 := by
  obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 s.2
  rwa [domain_eq_of_mem_function hs]

/-- The empty sequence. -/
noncomputable def nil : Str V α := ⟨∅, mem_finSeq_iff.2 ⟨∅, empty_mem_ω,
  mem_function.intro (by simp) (by simp)⟩⟩

/-- The sequence `s` followed by `a`. -/
noncomputable def snoc (s : Str V α) (a : α) : Str V α :=
  ⟨insert ⟨domain s.1, c a⟩ₖ s.1, mem_finSeq_iff.2 ⟨succ (domain s.1), ω_succ_closed s.len.2,
    insert_mem_function s.mem_function (code_mem a)⟩⟩

@[inherit_doc] infixl:67 " ⌢ " => snoc

lemma code_nil : c (nil : Str V α) = ∅ := rfl

lemma code_snoc (s : Str V α) (a : α) :
    c (s ⌢ a) = insert ⟨domain (c s), c a⟩ₖ (c s) := rfl

lemma code_len (s : Str V α) : c s.len = domain (c s) := rfl

noncomputable instance : Inhabited (Str V α) := ⟨nil⟩

@[simp] lemma len_nil : (nil : Str V α).len = 0 := Subtype.ext domain_empty

@[simp] lemma len_snoc (s : Str V α) (a : α) : (s ⌢ a).len = s.len + 1 := by
  rw [← N.succ_eq]
  exact Subtype.ext (domain_eq_of_mem_function (insert_mem_function s.mem_function (code_mem a)))

lemma snoc_ne_nil (s : Str V α) (a : α) : s ⌢ a ≠ nil := fun h =>
  N.add_one_ne_zero' s.len (by rw [← len_snoc s a, h, len_nil])

lemma snoc_inj {s t : Str V α} {a b : α} : s ⌢ a = t ⌢ b ↔ s = t ∧ a = b := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hl : s.len = t.len := by
    have := congrArg len h
    rw [len_snoc, len_snoc] at this
    exact N.add_one_inj' this
  have hd : domain s.1 = domain t.1 := congrArg Subtype.val hl
  have hv : insert ⟨domain s.1, c a⟩ₖ s.1 = insert ⟨domain t.1, c b⟩ₖ t.1 := congrArg Subtype.val h
  have hs : ∀ (r : Str V α) z, ⟨domain r.1, z⟩ₖ ∉ r.1 := fun r z h =>
    mem_irrefl _ (mem_of_mem_functions r.mem_function h).1
  rw [hd] at hv
  constructor
  · refine Subtype.ext (mem_ext_iff.2 fun p => ?_)
    have hp := mem_ext_iff.1 hv p
    simp only [mem_insert] at hp
    constructor
    · intro h
      rcases hp.1 (.inr h) with rfl | h'
      · exact absurd h (hd ▸ hs s _)
      · exact h'
    · intro h
      rcases hp.2 (.inr h) with rfl | h'
      · exact absurd h (hs t _)
      · exact h'
  · have : ⟨domain t.1, c a⟩ₖ ∈ insert ⟨domain t.1, c b⟩ₖ t.1 := hv ▸ (by simp)
    rcases mem_insert.1 this with h' | h'
    · simpa using h'
    · exact absurd h' (hs t _)

/-- A sequence of length `n + 1` is a sequence of length `n` followed by one entry. -/
lemma exists_snoc {s : Str V α} {n : N V} (h : s.len = n + 1) : ∃ t a, t.len = n ∧ s = t ⌢ a := by
  have hd : domain s.1 = succ n.1 := by
    have := congrArg Subtype.val h; rw [← N.succ_eq] at this; exact this
  have hs := s.mem_function
  rw [hd] at hs
  obtain ⟨y, hy, hny⟩ := exists_of_mem_function hs n.1 (by simp)
  obtain ⟨a, rfl⟩ := exists_code hy
  have hfun : IsFunction s.1 := .of_mem hs
  have ht : s.1 ↾ n.1 ∈ ICode.carrier (V := V) α ^ n.1 := by
    refine mem_function.intro (fun p hp => ?_) fun k hk => ?_
    · obtain ⟨hp, x, hx, y, rfl⟩ := mem_restrict_iff.1 hp
      exact kpair_mem_iff.2 ⟨hx, (mem_of_mem_functions hs hp).2⟩
    · obtain ⟨y, hy, hu⟩ := exists_unique_of_mem_function hs k (mem_succ_iff.2 (.inr hk))
      exact ⟨y, kpair_mem_restrict_iff.2 ⟨hy, hk⟩, fun z hz => hu z (kpair_mem_restrict_iff.1 hz).1⟩
  have htd : domain (s.1 ↾ n.1) = n.1 := domain_eq_of_mem_function ht
  refine ⟨⟨s.1 ↾ n.1, mem_finSeq_iff.2 ⟨n.1, n.2, ht⟩⟩, a, Subtype.ext htd, Subtype.ext ?_⟩
  change s.1 = insert ⟨domain (s.1 ↾ n.1), c a⟩ₖ (s.1 ↾ n.1)
  rw [htd]
  refine mem_ext_iff.2 fun p => ?_
  rw [mem_insert, mem_restrict_iff]
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hs p hp)
    rcases mem_succ_iff.1 hx with rfl | hx
    · exact .inl (by rw [hfun.unique hp hny])
    · exact .inr ⟨hp, x, hx, y, rfl⟩
  · rintro (rfl | ⟨hp, -⟩)
    · exact hny
    · exact hp

end Str

variable {γ : Type v₁} [ICode V γ]

lemma Internal.len {f : γ → Str V α} (hf : Internal V f) : Internal V fun x => (f x).len := by
  have : Internal V fun s : Str V α => s.len :=
    .of_definable (fun x y => y = domain x) (by definability) fun a b =>
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact this.comp hf

lemma Internal.snoc {f : γ → Str V α} {g : γ → α} (hf : Internal V f) (hg : Internal V g) :
    Internal V fun x => f x ⌢ g x := by
  have : Internal V fun p : Str V α × α => p.1 ⌢ p.2 := by
    refine .of_definable (fun p y => ∃ s a, p = ⟨s, a⟩ₖ ∧ y = insert ⟨domain s, a⟩ₖ s)
      (by definability) ?_
    rintro ⟨s, a⟩ t
    have key : t = s ⌢ a ↔ c t = insert ⟨domain (c s), c a⟩ₖ (c s) := by
      rw [← Str.code_snoc]; exact code_eq_iff.symm
    refine Iff.trans ⟨?_, fun h => ⟨c s, c a, code_pair s a, h⟩⟩ key.symm
    rintro ⟨s', a', h, h'⟩
    rw [code_pair, kpair_iff] at h
    rw [h', h.1, h.2]
  exact Internal.comp₂ (f := Str.snoc) this hf hg

attribute [internal] Internal.len Internal.snoc

namespace Str

/-- Induction on finite sequences, for internal properties. -/
@[elab_as_elim]
theorem ind {P : Str V α → Prop} (hP : Internal V P) (nil : P nil)
    (snoc : ∀ s a, P s → P (s ⌢ a)) (s : Str V α) : P s := by
  have : ∀ n : N V, ∀ s : Str V α, s.len = n → P s := fun n => by
    induction n using N.ind with
    | hP => internal
    | zero =>
      intro s hs
      have : domain s.1 = ∅ := congrArg Subtype.val hs
      have h := s.mem_function
      rw [this] at h
      have : s = Str.nil := Subtype.ext (by
        refine mem_ext_iff.2 fun p => ⟨fun hp => ?_, fun hp => absurd hp (by simp [Str.nil])⟩
        simpa using subset_prod_of_mem_function h p hp)
      exact this ▸ nil
    | succ n ih =>
      intro s hs
      obtain ⟨t, a, ht, rfl⟩ := exists_snoc hs
      exact snoc t a (ih t ht)
  exact this _ s rfl

lemma eq_nil_of_len {s : Str V α} (h : s.len = 0) : s = nil := by
  induction s using Str.ind with
  | hP => internal
  | nil => rfl
  | snoc s a _ => exact absurd (len_snoc s a ▸ h) (N.add_one_ne_zero' _)

end Str

/-! ### Recursion on finite sequences -/

section recursion

variable {β : Type v₂} [ICode V β] [Inhabited β]

/-- `(s, b)` lies in every set that contains `(∅, a)` and is closed under the recursion step. -/
def StrGraph (a : β) (F : IFun V ((Str V α × α) × β) β) (s : Str V α) (b : β) : Prop :=
  ∀ S : IFun V (Str V α × β) Prop, S (Str.nil, a) →
    (∀ t x d, S (t, d) → S (t ⌢ x, F ((t, x), d))) → S (s, b)

lemma StrGraph.internal {a : γ → β} {F : γ → IFun V ((Str V α × α) × β) β}
    {n : γ → Str V α} {b : γ → β} (ha : Internal V a) (hF : Internal V F) (hn : Internal V n)
    (hb : Internal V b) : Internal V fun x => StrGraph (a x) (F x) (n x) (b x) := by
  unfold StrGraph
  internal

variable {a : β} {F : IFun V ((Str V α × α) × β) β}

lemma StrGraph.nil : StrGraph a F Str.nil a := fun _ h _ => h

lemma StrGraph.snoc {s : Str V α} {b : β} (h : StrGraph a F s b) (x : α) :
    StrGraph a F (s ⌢ x) (F ((s, x), b)) := fun S h₀ h₁ => h₁ _ _ _ (h S h₀ h₁)

lemma StrGraph.existsUnique (a : β) (F : IFun V ((Str V α × α) × β) β) (s : Str V α) :
    ∃! b, StrGraph a F s b := by
  have hG : Internal V fun p : Str V α × β => StrGraph a F p.1 p.2 :=
    StrGraph.internal (.const _) (.const _) (by internal) (by internal)
  induction s using Str.ind with
  | hP => exact Internal.existsUnique hG
  | nil =>
    refine ⟨a, .nil, fun b hb => ?_⟩
    refine (hb ⟨fun p => StrGraph a F p.1 p.2 ∧ (p.1 = Str.nil → p.2 = a), by internal⟩
      ⟨.nil, fun _ => rfl⟩ fun t x d h => ⟨h.1.snoc x, fun h' => ?_⟩).2 rfl
    exact absurd h' (Str.snoc_ne_nil _ _)
  | snoc s x ih =>
    obtain ⟨b, hb, hu⟩ := ih
    refine ⟨_, hb.snoc x, fun d hd => ?_⟩
    refine (hd ⟨fun p => StrGraph a F p.1 p.2 ∧ (p.1 = s ⌢ x → p.2 = F ((s, x), b)), by internal⟩
      ⟨.nil, fun h => absurd h.symm (Str.snoc_ne_nil _ _)⟩
      fun t y d h => ⟨h.1.snoc y, fun h' => ?_⟩).2 rfl
    obtain ⟨rfl, rfl⟩ := Str.snoc_inj.1 h'
    exact congrArg (fun d => F ((t, y), d)) (hu _ h.1)

/-- The function with value `a` at the empty sequence and `r(s ⌢ x) = F((s, x), r(s))`. -/
noncomputable def srec (a : β) (F : IFun V ((Str V α × α) × β) β) (s : Str V α) : β :=
  ithe (StrGraph a F s)

lemma srec_spec (s : Str V α) : StrGraph a F s (srec a F s) :=
  ithe_spec (StrGraph.existsUnique a F s)

@[simp] lemma srec_nil : srec a F Str.nil = a :=
  (StrGraph.existsUnique a F _).unique (srec_spec _) .nil

@[simp] lemma srec_snoc (s : Str V α) (x : α) : srec a F (s ⌢ x) = F ((s, x), srec a F s) :=
  (StrGraph.existsUnique a F _).unique (srec_spec _) ((srec_spec s).snoc x)

lemma Internal.srec {a : γ → β} {F : γ → IFun V ((Str V α × α) × β) β}
    {n : γ → Str V α} (ha : Internal V a) (hF : Internal V F) (hn : Internal V n) :
    Internal V fun x => srec (a x) (F x) (n x) := by
  refine Internal.ithe (P := fun x => StrGraph (a x) (F x) (n x)) ?_
  exact StrGraph.internal (by internal) (by internal) (by internal) (by internal)

end recursion

attribute [internal] Internal.srec

/-! ### Infinite sequences -/

/-- The first `n` entries of an infinite sequence. -/
noncomputable def res (x : IFun V (N V) α) (n : N V) : Str V α :=
  nrec Str.nil ⟨fun p => p.2 ⌢ x p.1, by internal⟩ n

@[simp] lemma res_zero (x : IFun V (N V) α) : res x 0 = Str.nil := nrec_zero

@[simp] lemma res_succ (x : IFun V (N V) α) (n : N V) : res x (n + 1) = res x n ⌢ x n := by
  rw [← N.succ_eq]; exact nrec_succ n

lemma Internal.res {x : γ → IFun V (N V) α} {n : γ → N V} (hx : Internal V x) (hn : Internal V n) :
    Internal V fun i => res (x i) (n i) := by
  unfold Blackwell.res; internal

attribute [internal] Internal.res

@[simp] lemma len_res (x : IFun V (N V) α) (n : N V) : (res x n).len = n := by
  induction n using N.ind with
  | hP => internal
  | zero => simp
  | succ n ih => rw [res_succ, Str.len_snoc, ih]

lemma res_inj {x y : IFun V (N V) α} {n : N V} (h : res x n = res y n) : ∀ m < n, x m = y m := by
  induction n using N.ind with
  | hP => internal
  | zero => exact fun m hm => absurd hm (not_lt.2 (zero_le))
  | succ n ih =>
    rw [res_succ, res_succ, Str.snoc_inj] at h
    intro m hm
    rcases (N.lt_add_one_iff'.1 hm).lt_or_eq with hm | rfl
    · exact ih h.1 m hm
    · exact h.2

lemma res_congr {x y : IFun V (N V) α} {n : N V} (h : ∀ m < n, x m = y m) : res x n = res y n := by
  induction n using N.ind with
  | hP => internal
  | zero => simp
  | succ n ih =>
    rw [res_succ, res_succ, ih fun m hm => h m (hm.trans (N.lt_add_one' n)), h n (N.lt_add_one' n)]

lemma res_mono {x y : IFun V (N V) α} {m n : N V} (h : res x n = res y n) (hm : m ≤ n) :
    res x m = res y m := res_congr fun k hk => res_inj h k (hk.trans_le hm)

/-- The sequence that follows the rule `g` from the start: `x(n) = g(x ↾ n)`. -/
lemma exists_follow (g : IFun V (Str V α) α) : ∃ x : IFun V (N V) α, ∀ n, x n = g (res x n) := by
  let r : N V → Str V α := nrec Str.nil ⟨fun p => p.2 ⌢ g p.2, by internal⟩
  have hr : Internal V r := by simp only [r]; internal
  refine ⟨⟨fun n => g (r n), by internal⟩, fun n => ?_⟩
  have hs : ∀ n, r (n + 1) = r n ⌢ g (r n) := fun n => by rw [← N.succ_eq]; exact nrec_succ n
  have : res (⟨fun n => g (r n), by internal⟩ : IFun V (N V) α) n = r n := by
    induction n using N.ind with
    | hP => internal
    | zero => simp [r]
    | succ n ih => rw [res_succ, ih, hs]; rfl
  rw [this]; rfl

/-- Every finite sequence `s` can be continued by the rule `g`. -/
lemma exists_follow_from (s : Str V α) (g : IFun V (Str V α) α) :
    ∃ x : IFun V (N V) α, res x s.len = s ∧ ∀ n, s.len ≤ n → x n = g (res x n) := by
  classical
  induction s using Str.ind generalizing g with
  | hP => internal
  | nil =>
    obtain ⟨x, hx⟩ := exists_follow g
    exact ⟨x, by simp, fun n _ => hx n⟩
  | snoc s a ih =>
    obtain ⟨x, hx, hx'⟩ := ih ⟨fun t => if t = s then a else g t, by internal⟩
    have h₁ : x s.len = a := by rw [hx' _ le_rfl, hx]; simp
    refine ⟨x, by rw [Str.len_snoc, res_succ, hx, h₁], fun n hn => ?_⟩
    rw [Str.len_snoc, ← N.lt_iff_add_one_le] at hn
    rw [hx' n hn.le]
    have : res x n ≠ s := fun h => hn.ne (by rw [← h, len_res])
    simp [this]

/-- In the model, `res x n` is the restriction of `x` to `n`. -/
lemma code_res (x : IFun V (N V) α) (n : N V) : c (res x n) = (c x) ↾ (c n) := by
  have key : ∀ n : N V, ∀ (k : N V) (a : α), ⟨c k, c a⟩ₖ ∈ c (res x n) ↔ k < n ∧ a = x k := by
    intro n
    have hint : Internal V fun p : N V × N V × α => ⟨c p.2.1, c p.2.2⟩ₖ ∈ c (res x p.1) := by
      have : Internal V fun p : (N V × α) × Str V α => c p.1 ∈ c p.2 := by
        refine .prop_of_definable (fun p => ∃ x y, p = ⟨x, y⟩ₖ ∧ x ∈ y) (by definability) ?_
        rintro ⟨a, b⟩
        simp [code_pair]
      exact this.comp (f := fun p : (N V × α) × Str V α => c p.1 ∈ c p.2)
        (g := fun p : N V × N V × α => (p.2, res x p.1)) (by internal)
    induction n using N.ind with
    | hP =>
      refine Internal.forall (P := fun (n : N V) (k : N V) => ∀ a : α,
        ⟨c k, c a⟩ₖ ∈ c (res x n) ↔ k < n ∧ a = x k) ?_
      refine Internal.forall (P := fun (p : N V × N V) (a : α) =>
        ⟨c p.2, c a⟩ₖ ∈ c (res x p.1) ↔ p.2 < p.1 ∧ a = x p.2) ?_
      refine Internal.iff ?_ (by internal)
      exact hint.comp (g := fun p : (N V × N V) × α => (p.1.1, p.1.2, p.2)) (by internal)
    | zero => intro k a; simp [Str.code_nil]
    | succ n ih =>
      intro k a
      rw [res_succ, Str.code_snoc, mem_insert, ih, ← Str.code_len, len_res, ← code_pair,
        ← code_pair, code_eq_iff, Prod.mk.injEq, N.lt_add_one_iff', le_iff_eq_or_lt]
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact ⟨.inl rfl, rfl⟩
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | h, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨h, rfl⟩
  refine mem_ext_iff.2 fun q => ?_
  rw [mem_restrict_iff]
  constructor
  · intro hq
    obtain ⟨u, hu, y, hy, rfl⟩ :=
      mem_prod_iff.1 (subset_prod_of_mem_function (res x n).mem_function q hq)
    obtain ⟨a, rfl⟩ := exists_code hy
    have hu' : u ∈ c n := by
      have : domain (c (res x n)) = c n := by rw [← Str.code_len, len_res]
      rw [← this]; exact hu
    obtain ⟨k, rfl⟩ : ∃ k : N V, c k = u := by
      have : c (res x n) ∈ finSeq (ICode.carrier (V := V) α) := (res x n).2
      obtain ⟨m, hm, hs⟩ := mem_finSeq_iff.1 this
      have hum := (mem_of_mem_functions hs hq).1
      have h2 : u ∈ (ω : V) := by
        have hp := (mem_sep_iff.1 this).1
        exact (kpair_mem_iff.1 (mem_power_iff.1 hp _ hq)).1
      exact exists_code (α := N V) h2
    obtain ⟨-, rfl⟩ := (key n k a).1 hq
    exact ⟨mem_code_ifun.2 rfl, _, hu', _, rfl⟩
  · rintro ⟨hq, u, hu, y, rfl⟩
    have hx : c x ∈ ICode.carrier (V := V) α ^ ICode.carrier (V := V) (N V) := code_mem x
    obtain ⟨h₁, h₂⟩ := mem_of_mem_functions hx hq
    obtain ⟨k, rfl⟩ := exists_code h₁
    obtain ⟨a, rfl⟩ := exists_code h₂
    exact (key n k a).2 ⟨N.code_mem_code.1 hu, mem_code_ifun.1 hq⟩

end Blackwell
