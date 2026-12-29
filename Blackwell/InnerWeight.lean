import Blackwell.Comparison

/-!
# Closed sets, finite sums, and the inner weight

The inner weight `iw κ A ∅` was defined by certificates. Here it is shown to be the supremum of the
weights of the closed subsets of `A`, where the weight of a closed set `F` is the infimum over `m`
of the sum of the weights of all initial segments of length `m` of members of `F`.

* `levelSum g T m` is the sum of `g(s)` over the finitely many sequences `s` of length `m` with
  `T(s)`. It is defined by recursion on `m`, and `levelSum_of_enum` shows that it can be computed
  along any enumeration of these sequences. `exists_enum` shows that an enumeration exists.
* `isLUB_iw`: the characterization of `iw`.
-/

universe u v w

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {X : Type w} [ICode V X] [Fintype X] {α : Type*} [ICode V α]

/-! ### Finite sums over a level -/

lemma Internal.ind {T : α → IFun V (Str V X) Prop} (hT : Internal V T) :
    Internal V fun x => ind R (T x) := by
  classical
  unfold Blackwell.ind; internal

attribute [internal] Internal.ind

/-- The sum of `g(s)` over all `s` of length `m` with `T(s)`. -/
noncomputable def levelSum (g : IFun V (Str V X) R) (T : IFun V (Str V X) Prop) (m : N V) : R :=
  Ex ⟨fun _ => (1 : R), .const _⟩ ⟨fun s => g s * ind R T s, by internal⟩ m Str.nil

lemma Internal.levelSum {g : α → IFun V (Str V X) R} {T : α → IFun V (Str V X) Prop} {m : α → N V}
    (hg : Internal V g) (hT : Internal V T) (hm : Internal V m) :
    Internal V fun x => levelSum (g x) (T x) (m x) := by
  unfold Blackwell.levelSum; internal

attribute [internal] Internal.levelSum

/-- The sum with a single term. -/
lemma Ex_one_single (t : Str V X) (a : R) {g : IFun V (Str V X) R} (hg : ∀ s, s ≠ t → g s = 0)
    (ht : g t = a) :
    Ex (⟨fun _ => (1 : R), .const _⟩ : IFun V (Str V X × X) R) g t.len Str.nil = a := by
  classical
  induction t using Str.ind generalizing g with
  | hP => internal
  | nil => rw [Str.len_nil, Ex_zero, ht]
  | snoc t x ih =>
    rw [Str.len_snoc, Ex_add]
    refine ih (fun s hs => ?_) ?_
    · rw [Ex_one]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hg _ fun h => hs (Str.snoc_inj.1 h).1, mul_zero]
    · rw [Ex_one, Finset.sum_eq_single x (fun y _ hy => by
        rw [hg _ fun h => hy (Str.snoc_inj.1 h).2, mul_zero]) (by simp)]
      rw [ht, IFun.coe_mk, one_mul]

/-- `e` enumerates without repetitions, for the indices below `n`, the sequences of length `m` with
the property `T`. -/
structure IsEnum (T : IFun V (Str V X) Prop) (m n : N V) (e : IFun V (N V) (Str V X)) : Prop where
  mem : ∀ i < n, T (e i) ∧ (e i).len = m
  surj : ∀ t, T t → t.len = m → ∃ i < n, e i = t
  inj : ∀ i < n, ∀ j < n, e i = e j → i = j

lemma isEnum_iff {T : IFun V (Str V X) Prop} {m n : N V} {e : IFun V (N V) (Str V X)} :
    IsEnum T m n e ↔ (∀ i < n, T (e i) ∧ (e i).len = m) ∧
      (∀ t, T t → t.len = m → ∃ i < n, e i = t) ∧ (∀ i < n, ∀ j < n, e i = e j → i = j) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma Internal.isEnum {T : α → IFun V (Str V X) Prop} {m n : α → N V}
    {e : α → IFun V (N V) (Str V X)} (hT : Internal V T) (hm : Internal V m) (hn : Internal V n)
    (he : Internal V e) : Internal V fun x => IsEnum (T x) (m x) (n x) (e x) := by
  simp only [isEnum_iff]; internal

attribute [internal] Internal.isEnum

/-- **A finite sum does not depend on the enumeration.** If `s(0) = 0` and
`s(i + 1) = s(i) + g(e(i))` for an enumeration `e`, then `s(n)` is the sum over the level. -/
theorem levelSum_of_enum {g : IFun V (Str V X) R} {T : IFun V (Str V X) Prop} {m n : N V}
    {e : IFun V (N V) (Str V X)} (he : IsEnum T m n e) {s : IFun V (N V) R} (h₀ : s 0 = 0)
    (h₁ : ∀ i < n, s (i + 1) = s i + g (e i)) : s n = levelSum g T m := by
  classical
  -- the partial sums are the sums over the parts already enumerated
  have key : ∀ j, j ≤ n → s j = levelSum g ⟨fun t => ∃ i < j, e i = t, by internal⟩ m := by
    intro j
    induction j using N.ind with
    | hP => internal
    | zero =>
      intro _
      rw [h₀]
      unfold levelSum
      have : ∀ k : N V, ∀ h : Str V X, Ex (⟨fun _ => (1 : R), .const _⟩ : IFun V (Str V X × X) R)
          ⟨fun _ => (0 : R), .const _⟩ k h = 0 := fun k => by
        induction k using N.ind with
        | hP => internal
        | zero => intro h; rw [Ex_zero]; rfl
        | succ k ih => intro h; rw [Ex_succ]; simp only [ih, mul_zero, Finset.sum_const_zero]
      rw [← this m Str.nil]
      congr 2
      ext t
      change (0 : R) = g t * ind R ⟨fun t => ∃ i < (0 : N V), e i = t, _⟩ t
      rw [ind_neg (T := ⟨fun t => ∃ i < (0 : N V), e i = t, _⟩)
        (by rintro ⟨i, hi, -⟩; exact absurd hi (not_lt.2 zero_le)), mul_zero]
    | succ j ih =>
      intro hj
      have hj' : j < n := N.lt_iff_add_one_le.2 hj
      rw [h₁ j hj', ih hj'.le]
      obtain ⟨-, hl⟩ := he.mem j hj'
      have h₂ := Ex_one_single (e j) (g (e j))
        (g := ⟨fun t => g t * (if t = e j then 1 else 0), by internal⟩)
        (fun t ht => by simp [ht]) (by simp)
      rw [hl] at h₂
      unfold levelSum
      rw [← h₂, ← one_mul (Ex _ _ m Str.nil), ← one_mul (Ex _ (⟨fun t => g t *
        (if t = e j then 1 else 0), _⟩ : IFun V (Str V X) R) m Str.nil),
        ← Ex_linear (G := ⟨fun t => g t * ind R ⟨fun t => ∃ i < j + 1, e i = t, by internal⟩ t,
          by internal⟩) 1 1 fun t => ?_]
      simp only [IFun.coe_mk, one_mul]
      by_cases h₃ : t = e j
      · have h₄ : ¬ ∃ i < j, e i = t := by
          rintro ⟨i, hi, hi'⟩
          exact hi.ne (he.inj i (hi.trans hj') j hj' (hi'.trans h₃))
        rw [ind_pos (T := ⟨fun t => ∃ i < j + 1, e i = t, _⟩) ⟨j, N.lt_add_one' j, h₃.symm⟩,
          ind_neg (T := ⟨fun t => ∃ i < j, e i = t, _⟩) h₄, ite_eq_left h₃]
        ring
      · by_cases h₄ : ∃ i < j, e i = t
        · obtain ⟨i, hi, hi'⟩ := h₄
          rw [ind_pos (T := ⟨fun t => ∃ i < j + 1, e i = t, _⟩)
              ⟨i, hi.trans (N.lt_add_one' j), hi'⟩,
            ind_pos (T := ⟨fun t => ∃ i < j, e i = t, _⟩) ⟨i, hi, hi'⟩, ite_eq_right h₃]
          ring
        · rw [ind_neg (T := ⟨fun t => ∃ i < j + 1, e i = t, _⟩) (by
              rintro ⟨i, hi, hi'⟩
              rcases (N.lt_add_one_iff'.1 hi).lt_or_eq with hi | rfl
              · exact h₄ ⟨i, hi, hi'⟩
              · exact h₃ hi'.symm),
            ind_neg (T := ⟨fun t => ∃ i < j, e i = t, _⟩) h₄, ite_eq_right h₃]
          ring
  rw [key n le_rfl]
  unfold levelSum
  -- at level `m` the enumerated sequences are those in `T`
  have hcongr : ∀ k : N V, ∀ h : Str V X, h.len + k = m →
      Ex (⟨fun _ => (1 : R), .const _⟩ : IFun V (Str V X × X) R)
        ⟨fun t => g t * ind R ⟨fun t => ∃ i < n, e i = t, by internal⟩ t, by internal⟩ k h =
      Ex (⟨fun _ => (1 : R), .const _⟩ : IFun V (Str V X × X) R)
        ⟨fun t => g t * ind R T t, by internal⟩ k h := fun k => by
    induction k using N.ind with
    | hP => internal
    | zero =>
      intro h hl
      rw [add_zero] at hl
      rw [Ex_zero, Ex_zero]
      simp only [IFun.coe_mk]
      by_cases hT : T h
      · rw [ind_pos hT, ind_pos (T := ⟨fun t => ∃ i < n, e i = t, _⟩) (he.surj h hT hl)]
      · rw [ind_neg hT, ind_neg (T := ⟨fun t => ∃ i < n, e i = t, _⟩) (by
          rintro ⟨i, hi, rfl⟩; exact hT (he.mem i hi).1)]
    | succ k ih =>
      intro h hl
      rw [Ex_succ, Ex_succ]
      exact Finset.sum_congr rfl fun x _ => by
        rw [ih (h ⌢ x) (by rw [Str.len_snoc, add_assoc, add_comm 1 k, hl])]
  exact hcongr m Str.nil (by simp)

/-- The sequences of a given length with a given property can be enumerated. -/
theorem exists_enum (m : N V) :
    ∀ T : IFun V (Str V X) Prop, ∃ n e, IsEnum T m n e := by
  classical
  induction m using N.ind with
  | hP => internal
  | zero =>
    intro T
    by_cases h : T Str.nil
    · refine ⟨1, ⟨fun _ => Str.nil, .const _⟩, fun i _ => ⟨h, by simp⟩, fun t _ ht => ?_,
        fun i hi j hj _ => ?_⟩
      · exact ⟨0, zero_lt_one, (Str.eq_nil_of_len ht).symm⟩
      · have : ∀ i : N V, i < 1 → i = 0 := fun i hi => by
          rw [← zero_add (1 : N V)] at hi
          exact le_antisymm (N.lt_add_one_iff'.1 hi) zero_le
        rw [this i hi, this j hj]
    · refine ⟨0, ⟨fun _ => Str.nil, .const _⟩, fun i hi => absurd hi (not_lt.2 zero_le),
        fun t ht hl => ?_, fun i hi => absurd hi (not_lt.2 zero_le)⟩
      rw [Str.eq_nil_of_len hl] at ht; exact absurd ht h
  | succ m ih =>
    intro T
    -- treat the possible last entries one after the other
    have key : ∀ F : Finset X, ∃ (n : N V) (e : IFun V (N V) (Str V X)),
        (∀ i < n, T (e i) ∧ (e i).len = m + 1 ∧ ∃ s, ∃ x ∈ F, e i = s ⌢ x) ∧
        (∀ s, ∀ x ∈ F, T (s ⌢ x) → s.len = m → ∃ i < n, e i = s ⌢ x) ∧
        (∀ i < n, ∀ j < n, e i = e j → i = j) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        exact ⟨0, ⟨fun _ => Str.nil, .const _⟩, fun i hi => absurd hi (not_lt.2 zero_le),
          by simp, fun i hi => absurd hi (not_lt.2 zero_le)⟩
      | insert a F ha ihF =>
        obtain ⟨n, e, h₁, h₂, h₃⟩ := ihF
        obtain ⟨n', e', h₄, h₅, h₆⟩ := ih ⟨fun s => T (s ⌢ a), by internal⟩
        let E : IFun V (N V) (Str V X) := ⟨fun i => if i < n then e i else
          ithe fun t => ∃ j, i = n + j ∧ t = e' j ⌢ a, by internal⟩
        have E₁ : ∀ i < n, E i = e i := fun i hi => by simp [E, hi]
        have E₂ : ∀ j, E (n + j) = e' j ⌢ a := fun j => by
          simp only [E, IFun.coe_mk, not_lt.2 (le_self_add : n ≤ n + j), ite_false]
          refine ithe_eq ⟨j, rfl, rfl⟩ ?_
          rintro t ⟨k, hk, rfl⟩
          rw [add_left_cancel hk]
        have split : ∀ i < n + n', i < n ∨ ∃ j < n', i = n + j := fun i hi => by
          rcases lt_or_ge i n with h | ⟨j, rfl⟩
          · exact .inl h
          · exact .inr ⟨j, lt_of_add_lt_add_left hi, rfl⟩
        refine ⟨n + n', E, fun i hi => ?_, fun s x hx hT hl => ?_, fun i hi j hj hij => ?_⟩
        · rcases split i hi with h | ⟨j, hj, rfl⟩
          · rw [E₁ i h]
            obtain ⟨a₁, a₂, s, x, hx, a₃⟩ := h₁ i h
            exact ⟨a₁, a₂, s, x, Finset.mem_insert_of_mem hx, a₃⟩
          · rw [E₂]
            obtain ⟨a₁, a₂⟩ := h₄ j hj
            exact ⟨a₁, by rw [Str.len_snoc, a₂], _, a, Finset.mem_insert_self _ _, rfl⟩
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · obtain ⟨j, hj, hj'⟩ := h₅ s hT hl
            exact ⟨n + j, add_lt_add_right hj n, by rw [E₂, hj']⟩
          · obtain ⟨i, hi, hi'⟩ := h₂ s x hx hT hl
            exact ⟨i, lt_of_lt_of_le hi le_self_add, by rw [E₁ i hi, hi']⟩
        · rcases split i hi with h | ⟨k, hk, rfl⟩ <;> rcases split j hj with h' | ⟨l, hl, rfl⟩
          · rw [E₁ i h, E₁ j h'] at hij; exact h₃ i h j h' hij
          · rw [E₁ i h, E₂] at hij
            obtain ⟨-, -, s, x, hx, a₃⟩ := h₁ i h
            rw [a₃] at hij
            exact absurd ((Str.snoc_inj.1 hij).2 ▸ hx) ha
          · rw [E₁ j h', E₂] at hij
            obtain ⟨-, -, s, x, hx, a₃⟩ := h₁ j h'
            rw [a₃] at hij
            exact absurd ((Str.snoc_inj.1 hij).2 ▸ hx) ha
          · rw [E₂, E₂] at hij
            rw [h₆ k hk l hl (Str.snoc_inj.1 hij).1]
    obtain ⟨n, e, h₁, h₂, h₃⟩ := key Finset.univ
    refine ⟨n, e, fun i hi => ⟨(h₁ i hi).1, (h₁ i hi).2.1⟩, fun t hT hl => ?_, h₃⟩
    obtain ⟨s, x, hs, rfl⟩ := Str.exists_snoc hl
    exact h₂ s x (Finset.mem_univ _) hT hs

/-- The level sums of the weights are means. -/
lemma levelSum_wt (κ : IFun V (Str V X × X) R) (T : IFun V (Str V X) Prop) (m : N V) :
    levelSum ⟨fun s => wt κ s, by internal⟩ T m = Ex κ (ind R T) m Str.nil := by
  have key : ∀ m : N V, ∀ h : Str V X, Ex ⟨fun _ => (1 : R), .const _⟩
      ⟨fun s => wt κ s * ind R T s, by internal⟩ m h = wt κ h * Ex κ (ind R T) m h := fun m => by
    induction m using N.ind with
    | hP => internal
    | zero => intro h; rw [Ex_zero, Ex_zero]; rfl
    | succ m ih =>
      intro h
      rw [Ex_succ, Ex_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih, IFun.coe_mk, one_mul, wt_snoc, mul_assoc]
  have := key m Str.nil
  rwa [wt_nil, one_mul] at this

/-! ### Closed sets -/

/-- `F` is closed: each sequence outside `F` has an initial segment that no member of `F` has. -/
def IsClosedSeq (F : SeqSet V X) : Prop := ∀ z, ¬ F z → ∃ n, ∀ y, F y → res y n ≠ res z n

lemma Internal.isClosedSeq {F : α → SeqSet V X} (hF : Internal V F) :
    Internal V fun x => IsClosedSeq (F x) := by unfold IsClosedSeq; internal

/-- The initial segments of the members of `F`. -/
def segments (F : SeqSet V X) : IFun V (Str V X) Prop := ⟨fun s => ∃ z, F z ∧ res z s.len = s,
  by internal⟩

lemma Internal.segments {F : α → SeqSet V X} (hF : Internal V F) :
    Internal V fun x => segments (F x) := by unfold Blackwell.segments; internal

attribute [internal] Internal.isClosedSeq Internal.segments

lemma Internal.lim {κ : IFun V (Str V X × X) R} {T : α → IFun V (Str V X) Prop}
    (hT : Internal V T) : Internal V fun x => lim κ (T x) := by unfold Blackwell.lim; internal

attribute [internal] Internal.lim

lemma segments_isTree (F : SeqSet V X) : IsTree (segments F) := by
  rintro s x ⟨z, hz, h⟩
  rw [Str.len_snoc, res_succ, Str.snoc_inj] at h
  exact ⟨z, hz, h.1⟩

/-- **The inner weight.** `iw κ A ∅` is the least upper bound of the weights of the closed subsets
of `A`. Here `lim κ (segments F) ∅` is the infimum of the weights of the levels of `F`. -/
theorem isLUB_iw {κ : IFun V (Str V X × X) R} (hκ : IsKer κ) (A : SeqSet V X) :
    IsLUB {r | ∃ F : SeqSet V X, (∀ z, F z → A z) ∧ IsClosedSeq F ∧
      r = lim κ (segments F) Str.nil} (iw κ A Str.nil) := by
  constructor
  · rintro r ⟨F, hFA, hF, rfl⟩
    refine le_iw_of_tree hκ (segments_isTree F) (fun z hz _ => hFA z ?_) (lim_spec hκ _ _).1
    by_contra hn
    obtain ⟨n, hn⟩ := hF z hn
    obtain ⟨y, hy, h⟩ := hz n
    rw [len_res] at h; exact hn y hy h
  · intro b hb
    refine iw_le fun c hc => ?_
    -- the plays along which `c` is positive
    let F : SeqSet V X := ⟨fun z => ∀ m, posTree c (res z m), by internal⟩
    have down : ∀ (z : Seq V X) (m d : N V), posTree c (res z (m + d)) → posTree c (res z m) :=
      fun z m d => by
        induction d using N.ind with
        | hP => internal
        | zero => simp
        | succ d ih => rw [← add_assoc, res_succ]; exact fun h => ih (posTree_isTree c _ _ h)
    -- every sequence with positive values along it is a segment of such a play
    have hseg : ∀ s, posTree c s → segments F s := fun s hs => by
      obtain ⟨z, hz, hz'⟩ := exists_branch hκ (fun t _ => hc.sub t (by simp))
        (posTree_pos hs)
      have up : ∀ d, posTree c (res z (s.len + d)) := fun d => by
        induction d using N.ind with
        | hP => internal
        | zero => rw [add_zero, hz]; exact hs
        | succ d ih =>
          rw [← add_assoc, res_succ, posTree_snoc, ← res_succ]
          exact ⟨ih, (hz' _ (by rw [add_assoc]; exact le_self_add)).1⟩
      refine ⟨z, fun m => ?_, hz⟩
      rcases le_total s.len m with ⟨d, rfl⟩ | ⟨d, hd⟩
      · exact up d
      · exact down z m d (by rw [← hd, hz]; exact hs)
    refine le_trans ?_ (hb ⟨F, fun z hz => hc.good z (by simp) fun m _ => posTree_pos (hz m),
      fun z hz => ?_, rfl⟩)
    · refine (lim_spec hκ _ _).2 _ fun k => (hc.le_Ex_posTree hκ k).trans
        (Ex_mono hκ (fun s => ?_) _ _)
      by_cases hs : posTree c s
      · rw [ind_pos hs, ind_pos (hseg s hs)]
      · rw [ind_neg hs]; exact ind_nonneg _ _
    · by_contra hn
      push Not at hn
      refine hz fun m => ?_
      obtain ⟨y, hy, h⟩ := hn m
      rw [← h]; exact hy m

end Blackwell
