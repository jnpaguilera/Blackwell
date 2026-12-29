import Blackwell.Reals

/-!
# Expectations and inner weights along finite histories

`X` is a finite set of moves, for example `Bool` or `Bool × Bool`. Transition probabilities
`κ(h, x)` assign to every finite history `h` a probability distribution on `X`.

* `Ex κ g k h` is the mean of `g` after `k` more rounds from the history `h`. The number `k` is a
  natural number of the model, and `Ex` is defined by recursion on `k`; each step is a sum over the
  finite set `X`.
* A *certificate* for a set `A` of infinite plays is a function `c` with values in `[0, 1]` such
  that `c(s) ≤ ∑ x, κ(s, x) · c(s ⌢ x)`, and such that every play along which `c` is positive lies
  in `A`. The inner weight `iw κ A h` is the supremum of `c(h)` over all certificates. It is shown
  in `Blackwell.InnerWeight` that for the empty history this is the supremum of the weights of the
  closed subsets of `A`.

Working with certificates replaces compactness arguments: from a positive value one moves on to a
successor with a positive value, and the first such successor in a fixed enumeration of `X` is a
definable choice.
-/

universe u v w

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

section
variable (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Infinite sequences of elements of `X` in the model. -/
abbrev Seq (X : Type w) [ICode V X] := IFun V (N V) X

/-- Sets of infinite sequences of elements of `X` in the model. -/
abbrev SeqSet (X : Type w) [ICode V X] := IFun V (Seq V X) Prop
end

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {X : Type w} [ICode V X] [Fintype X] {α : Type*} [ICode V α]

/-- Transition probabilities: `κ(h, x)` is the probability of `x` after the history `h`. -/
structure IsKer (κ : IFun V (Str V X × X) R) : Prop where
  nonneg : ∀ h x, 0 ≤ κ (h, x)
  sum_one : ∀ h, ∑ x, κ (h, x) = 1

/-! ### Expectations -/

/-- The mean of `g` after `k` more rounds: `Ex κ g 0 = g` and
`Ex κ g (k + 1) h = ∑ x, κ(h, x) · Ex κ g k (h ⌢ x)`. -/
noncomputable def Ex (κ : IFun V (Str V X × X) R) (g : IFun V (Str V X) R) (k : N V) :
    IFun V (Str V X) R :=
  nrec g ⟨fun p => ⟨fun h => ∑ x, κ (h, x) * p.2 (h ⌢ x), by internal⟩, by internal⟩ k

lemma Internal.Ex {κ : α → IFun V (Str V X × X) R} {g : α → IFun V (Str V X) R} {k : α → N V}
    (hκ : Internal V κ) (hg : Internal V g) (hk : Internal V k) :
    Internal V fun x => Ex (κ x) (g x) (k x) := by
  unfold Blackwell.Ex; internal

attribute [internal] Internal.Ex

variable {κ κ' : IFun V (Str V X × X) R} {g g' : IFun V (Str V X) R}

@[simp] lemma Ex_zero (κ : IFun V (Str V X × X) R) (g : IFun V (Str V X) R) :
    Ex κ g (0 : N V) = g := nrec_zero

lemma Ex_succ (κ : IFun V (Str V X × X) R) (g : IFun V (Str V X) R) (k : N V) (h : Str V X) :
    Ex κ g (k + 1) h = ∑ x, κ (h, x) * Ex κ g k (h ⌢ x) := by
  unfold Ex; rw [← N.succ_eq, nrec_succ]; rfl

lemma Ex_one (κ : IFun V (Str V X × X) R) (g : IFun V (Str V X) R) (h : Str V X) :
    Ex κ g (1 : N V) h = ∑ x, κ (h, x) * g (h ⌢ x) := by
  have := Ex_succ κ g 0 h
  rwa [zero_add, Ex_zero] at this

/-- Taking the mean in two steps. -/
lemma Ex_add (κ : IFun V (Str V X × X) R) (g : IFun V (Str V X) R) (k l : N V) :
    Ex κ g (k + l) = Ex κ (Ex κ g l) k := by
  ext h
  induction k using N.ind generalizing h with
  | hP => internal
  | zero => rw [zero_add, Ex_zero]
  | succ k ih =>
    rw [add_right_comm, Ex_succ, Ex_succ]
    simp only [ih]

/-- The mean is monotone. It suffices to compare the two functions at histories of the right length
that satisfy a property `I` which holds at the start and is preserved by moves of nonzero
probability. -/
lemma Ex_mono_of (hκ : IsKer κ) (I : IFun V (Str V X) Prop)
    (hI : ∀ s x, I s → κ (s, x) ≠ 0 → I (s ⌢ x)) {k : N V} {h : Str V X} (h₀ : I h)
    (hg : ∀ s, I s → s.len = h.len + k → g s ≤ g' s) : Ex κ g k h ≤ Ex κ g' k h := by
  induction k using N.ind generalizing h with
  | hP => internal
  | zero => rw [Ex_zero, Ex_zero]; exact hg h h₀ (by simp)
  | succ k ih =>
    rw [Ex_succ, Ex_succ]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : κ (h, x) = 0
    · simp [hx]
    · refine mul_le_mul_of_nonneg_left (ih (hI h x h₀ hx) fun s hs hl => hg s hs ?_)
        (hκ.nonneg _ _)
      rw [hl, Str.len_snoc, add_assoc, add_comm 1 k]

lemma Ex_mono (hκ : IsKer κ) (hg : ∀ s, g s ≤ g' s) (k : N V) (h : Str V X) :
    Ex κ g k h ≤ Ex κ g' k h :=
  Ex_mono_of hκ ⟨fun _ => True, by internal⟩ (fun _ _ _ _ => trivial) trivial fun s _ _ => hg s

/-- The mean depends only on the values at histories of the right length with property `I`. -/
lemma Ex_congr_of (hκ : IsKer κ) (I : IFun V (Str V X) Prop)
    (hI : ∀ s x, I s → κ (s, x) ≠ 0 → I (s ⌢ x)) {k : N V} {h : Str V X} (h₀ : I h)
    (hg : ∀ s, I s → s.len = h.len + k → g s = g' s) : Ex κ g k h = Ex κ g' k h :=
  le_antisymm (Ex_mono_of hκ I hI h₀ fun s hs hl => (hg s hs hl).le)
    (Ex_mono_of hκ I hI h₀ fun s hs hl => (hg s hs hl).ge)

/-- The mean depends only on the transition probabilities at the histories in between. -/
lemma Ex_congr_ker {k : N V} {h : Str V X}
    (hκ : ∀ s x, h.len ≤ s.len → s.len < h.len + k → κ (s, x) = κ' (s, x)) :
    Ex κ g k h = Ex κ' g k h := by
  induction k using N.ind generalizing h with
  | hP => internal
  | zero => rw [Ex_zero, Ex_zero]
  | succ k ih =>
    rw [Ex_succ, Ex_succ]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h₁ : h.len < h.len + (k + 1) := by
      rw [← add_assoc]; exact N.lt_add_one_iff'.2 le_self_add
    rw [hκ h x le_rfl h₁, ih fun s y hs hs' => hκ s y ?_ ?_]
    · rw [Str.len_snoc] at hs; exact (N.lt_add_one' _).le.trans hs
    · rwa [Str.len_snoc, add_assoc, add_comm 1 k] at hs'

/-- The mean is linear. -/
lemma Ex_linear {G : IFun V (Str V X) R} (a b : R) (hG : ∀ s, G s = a * g s + b * g' s) (k : N V)
    (h : Str V X) : Ex κ G k h = a * Ex κ g k h + b * Ex κ g' k h := by
  induction k using N.ind generalizing h with
  | hP => internal
  | zero => simp only [Ex_zero, hG]
  | succ k ih =>
    simp only [Ex_succ, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

lemma Ex_mul {G : IFun V (Str V X) R} (a : R) (hG : ∀ s, G s = a * g s) (k : N V) (h : Str V X) :
    Ex κ G k h = a * Ex κ g k h := by
  have := Ex_linear (κ := κ) (g := g) (g' := g) (G := G) a 0 (fun s => by rw [hG]; ring) k h
  rw [this]; ring

lemma Ex_sub {G : IFun V (Str V X) R} (hG : ∀ s, G s = g s - g' s) (k : N V) (h : Str V X) :
    Ex κ G k h = Ex κ g k h - Ex κ g' k h := by
  rw [Ex_linear (g := g) (g' := g') 1 (-1) (fun s => by rw [hG]; ring)]; ring

lemma Ex_const (hκ : IsKer κ) {b : R} (hg : ∀ s, g s = b) (k : N V) (h : Str V X) :
    Ex κ g k h = b := by
  induction k using N.ind generalizing h with
  | hP => internal
  | zero => rw [Ex_zero, hg]
  | succ k ih => simp only [Ex_succ, ih, ← Finset.sum_mul, hκ.sum_one, one_mul]

/-- The mean of a function that is constant on the relevant histories. -/
lemma Ex_const_of (hκ : IsKer κ) (I : IFun V (Str V X) Prop)
    (hI : ∀ s x, I s → κ (s, x) ≠ 0 → I (s ⌢ x)) {k : N V} {h : Str V X} (h₀ : I h) {b : R}
    (hg : ∀ s, I s → s.len = h.len + k → g s = b) : Ex κ g k h = b :=
  (Ex_congr_of (g' := ⟨fun _ => b, .const _⟩) hκ I hI h₀ hg).trans (Ex_const hκ (fun _ => rfl) k h)

lemma Ex_nonneg (hκ : IsKer κ) (hg : ∀ s, 0 ≤ g s) (k : N V) (h : Str V X) : 0 ≤ Ex κ g k h := by
  have := Ex_mono (g := ⟨fun _ => (0 : R), .const _⟩) hκ hg k h
  rwa [Ex_const hκ (fun _ => rfl)] at this

/-! ### Certificates and inner weights -/

/-- A certificate for `A` from the history `h`. -/
structure IsCert (κ : IFun V (Str V X × X) R) (A : SeqSet V X) (h : Str V X)
    (c : IFun V (Str V X) R) : Prop where
  nonneg : ∀ s, 0 ≤ c s
  le_one : ∀ s, c s ≤ 1
  sub : ∀ s, h.len ≤ s.len → c s ≤ ∑ x, κ (s, x) * c (s ⌢ x)
  good : ∀ z : Seq V X, res z h.len = h → (∀ m, h.len ≤ m → 0 < c (res z m)) → A z

lemma isCert_iff {κ : IFun V (Str V X × X) R} {A : SeqSet V X} {h : Str V X}
    {c : IFun V (Str V X) R} : IsCert κ A h c ↔ (∀ s, 0 ≤ c s) ∧ (∀ s, c s ≤ 1) ∧
      (∀ s, h.len ≤ s.len → c s ≤ ∑ x, κ (s, x) * c (s ⌢ x)) ∧
      (∀ z : Seq V X, res z h.len = h → (∀ m, h.len ≤ m → 0 < c (res z m)) → A z) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

lemma Internal.isCert {κ : α → IFun V (Str V X × X) R} {A : α → SeqSet V X} {h : α → Str V X}
    {c : α → IFun V (Str V X) R} (hκ : Internal V κ) (hA : Internal V A) (hh : Internal V h)
    (hc : Internal V c) : Internal V fun x => IsCert (κ x) (A x) (h x) (c x) := by
  simp only [isCert_iff]; internal

attribute [internal] Internal.isCert

/-- The inner weight of `A` from the history `h`: the supremum of `c(h)` over all certificates. -/
noncomputable def iw (κ : IFun V (Str V X × X) R) (A : SeqSet V X) (h : Str V X) : R :=
  isup fun r => ∃ c, IsCert κ A h c ∧ c h = r

lemma Internal.iw {κ : α → IFun V (Str V X × X) R} {A : α → SeqSet V X} {h : α → Str V X}
    (hκ : Internal V κ) (hA : Internal V A) (hh : Internal V h) :
    Internal V fun x => iw (κ x) (A x) (h x) := by
  unfold Blackwell.iw; internal

attribute [internal] Internal.iw

variable {A B : SeqSet V X} {h : Str V X} {c : IFun V (Str V X) R}

lemma isCert_zero (κ : IFun V (Str V X × X) R) (A : SeqSet V X) (h : Str V X) :
    IsCert κ A h (⟨fun _ => 0, by internal⟩ : IFun V (Str V X) R) where
  nonneg _ := le_rfl
  le_one _ := zero_le_one
  sub s _ := by simp
  good z _ hp := absurd (hp h.len le_rfl) (lt_irrefl _)

lemma iw_spec (κ : IFun V (Str V X × X) R) (A : SeqSet V X) (h : Str V X) :
    (∀ c, IsCert κ A h c → c h ≤ iw κ A h) ∧
      ∀ b, (∀ c, IsCert κ A h c → c h ≤ b) → iw κ A h ≤ b := by
  obtain ⟨h₁, h₂⟩ := isup_spec (V := V) (P := fun r => ∃ c, IsCert κ A h c ∧ c h = r) (by internal)
    ⟨0, _, isCert_zero κ A h, rfl⟩ ⟨1, by rintro _ ⟨c, hc, rfl⟩; exact hc.le_one h⟩
  exact ⟨fun c hc => h₁ _ ⟨c, hc, rfl⟩, fun b hb => h₂ b (by rintro _ ⟨c, hc, rfl⟩; exact hb c hc)⟩

lemma IsCert.le_iw (hc : IsCert κ A h c) : c h ≤ iw κ A h := (iw_spec κ A h).1 c hc

lemma iw_le {b : R} (hb : ∀ c, IsCert κ A h c → c h ≤ b) : iw κ A h ≤ b := (iw_spec κ A h).2 b hb

lemma exists_cert {r : R} (hr : r < iw κ A h) : ∃ c, IsCert κ A h c ∧ r < c h := by
  by_contra hn
  push Not at hn
  exact absurd (iw_le hn) (not_le.2 hr)

lemma iw_nonneg (κ : IFun V (Str V X × X) R) (A : SeqSet V X) (h : Str V X) : 0 ≤ iw κ A h :=
  (isCert_zero κ A h).le_iw

lemma iw_le_one (κ : IFun V (Str V X × X) R) (A : SeqSet V X) (h : Str V X) : iw κ A h ≤ 1 :=
  iw_le fun _ hc => hc.le_one h

/-- The inner weight from `h` depends only on the transition probabilities from `h` on. -/
theorem iw_congr (hκ : ∀ s x, h.len ≤ s.len → κ (s, x) = κ' (s, x)) : iw κ A h = iw κ' A h := by
  have key : ∀ κ κ' : IFun V (Str V X × X) R, (∀ s x, h.len ≤ s.len → κ (s, x) = κ' (s, x)) →
      iw κ A h ≤ iw κ' A h := fun κ κ' hk => iw_le fun c hc => IsCert.le_iw
    ⟨hc.1, hc.2, fun s hs => (hc.3 s hs).trans_eq (by simp only [hk _ _ hs]), hc.4⟩
  exact le_antisymm (key _ _ hκ) (key _ _ fun s x hs => (hκ s x hs).symm)

/-- The inner weight from `h` is at most the mean of the inner weights from the successors. -/
theorem iw_le_sum (hκ : IsKer κ) (A : SeqSet V X) (h : Str V X) :
    iw κ A h ≤ ∑ x, κ (h, x) * iw κ A (h ⌢ x) := by
  refine iw_le fun c hc => ?_
  rcases (hc.nonneg h).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hκ.nonneg _ _) (iw_nonneg _ _ _)
  · refine (hc.sub h le_rfl).trans (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (IsCert.le_iw ?_) (hκ.nonneg _ _))
    refine ⟨hc.1, hc.2, fun s hs => hc.3 s ?_, fun z hz hp => ?_⟩
    · rw [Str.len_snoc] at hs; exact (N.lt_add_one' _).le.trans hs
    · rw [Str.len_snoc, res_succ, Str.snoc_inj] at hz
      refine hc.4 z hz.1 fun m hm => ?_
      rcases hm.eq_or_lt with rfl | hm
      · rw [hz.1]; exact h0
      · exact hp m (by rw [Str.len_snoc]; exact N.lt_iff_add_one_le.1 hm)

/-- The inner weight at the start is at most the mean of the inner weights after `k` rounds. -/
theorem iw_le_Ex (hκ : IsKer κ) (A : SeqSet V X) {f : IFun V (Str V X) R}
    (hf : ∀ s, f s = iw κ A s) (k : N V) (h : Str V X) : iw κ A h ≤ Ex κ f k h := by
  induction k using N.ind generalizing h with
  | hP => internal
  | zero => rw [Ex_zero, hf]
  | succ k ih =>
    rw [Ex_succ]
    exact (iw_le_sum hκ A h).trans
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _) (hκ.nonneg _ _))

/-- If `c` is a submartingale and `c(h) > 0`, then some play extends `h`, makes only moves of
nonzero probability, and has `c > 0` along it. -/
lemma exists_branch (hκ : IsKer κ)
    (hs : ∀ s, h.len ≤ s.len → c s ≤ ∑ x, κ (s, x) * c (s ⌢ x)) (hp : 0 < c h) :
    ∃ z : Seq V X, res z h.len = h ∧
      ∀ m, h.len ≤ m → 0 < c (res z m) ∧ κ (res z m, z m) ≠ 0 := by
  classical
  have step : ∀ s, h.len ≤ s.len → 0 < c s → ∃ x, κ (s, x) ≠ 0 ∧ 0 < c (s ⌢ x) := fun s hl hc => by
    by_contra hn
    push Not at hn
    have : ∑ x, κ (s, x) * c (s ⌢ x) ≤ 0 := Finset.sum_nonpos fun x _ => by
      by_cases hx : κ (s, x) = 0
      · simp [hx]
      · exact mul_nonpos_of_nonneg_of_nonpos (hκ.nonneg _ _) (hn x hx)
    linarith [hs s hl]
  obtain ⟨x₀, -⟩ := step h le_rfl hp
  -- the first suitable successor in an enumeration of the finite set `X`
  have hg : ∀ F : Finset X, ∃ g : IFun V (Str V X) X, ∀ s,
      (∃ x ∈ F, κ (s, x) ≠ 0 ∧ 0 < c (s ⌢ x)) → κ (s, g s) ≠ 0 ∧ 0 < c (s ⌢ g s) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨⟨fun _ => x₀, .const _⟩, by simp⟩
    | insert a F ha ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨⟨fun s => if κ (s, a) ≠ 0 ∧ 0 < c (s ⌢ a) then a else g s, by internal⟩,
        fun s hs => ?_⟩
      by_cases h1 : κ (s, a) ≠ 0 ∧ 0 < c (s ⌢ a)
      · simp only [IFun.coe_mk]; rw [ite_eq_left h1]; exact h1
      · simp only [IFun.coe_mk]; rw [ite_eq_right h1]
        obtain ⟨x, hx, hx'⟩ := hs
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact absurd hx' h1
        · exact hg s ⟨x, hx, hx'⟩
  obtain ⟨g, hg⟩ := hg Finset.univ
  have hg' : ∀ s, h.len ≤ s.len → 0 < c s → κ (s, g s) ≠ 0 ∧ 0 < c (s ⌢ g s) := fun s hl hc =>
    hg s ((step s hl hc).imp fun x hx => ⟨Finset.mem_univ _, hx⟩)
  obtain ⟨z, hz, hz'⟩ := exists_follow_from h g
  have hc : ∀ m, h.len ≤ m → 0 < c (res z m) :=
    N.le_induction' (by internal) (by rw [hz]; exact hp) fun n hn hc => by
      rw [res_succ, hz' n hn]
      exact (hg' _ (by rwa [len_res]) hc).2
  refine ⟨z, hz, fun m hm => ⟨hc m hm, ?_⟩⟩
  rw [hz' m hm]
  exact (hg' _ (by rwa [len_res]) (hc m hm)).1

/-- Disjoint sets have inner weights with sum at most one. -/
theorem iw_add_le_one (hκ : IsKer κ) (h : Str V X) (hAB : ∀ z, ¬ (A z ∧ B z)) :
    iw κ A h + iw κ B h ≤ 1 := by
  have key : ∀ c c', IsCert κ A h c → IsCert κ B h c' → c h + c' h ≤ 1 := by
    intro c c' hc hc'
    by_contra hn
    push Not at hn
    -- the positive part of `c + c' - 1` is a submartingale
    obtain ⟨z, hz, hz'⟩ := exists_branch hκ (h := h)
      (c := ⟨fun s => max 0 (c s + c' s - 1), by internal⟩)
      (fun s hs => by
        simp only [IFun.coe_mk]
        refine max_le (Finset.sum_nonneg fun x _ =>
          mul_nonneg (hκ.nonneg _ _) (le_max_left _ _)) ?_
        have h1 := hc.sub s hs
        have h2 := hc'.sub s hs
        have h3 := hκ.sum_one s
        calc c s + c' s - 1 ≤ ∑ x, κ (s, x) * (c (s ⌢ x) + c' (s ⌢ x) - 1) := by
              simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one,
                h3]
              linarith
          _ ≤ _ := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (le_max_right _ _) (hκ.nonneg _ _))
      (by simp only [IFun.coe_mk]; exact lt_max_of_lt_right (by linarith))
    refine hAB z ⟨hc.good z hz fun m hm => ?_, hc'.good z hz fun m hm => ?_⟩
    all_goals
      have := (hz' m hm).1
      simp only [IFun.coe_mk, lt_max_iff, lt_irrefl, false_or] at this
      linarith [hc'.le_one (res z m), hc.le_one (res z m)]
  have h1 : iw κ A h ≤ 1 - iw κ B h := iw_le fun c hc => by
    have : iw κ B h ≤ 1 - c h := iw_le fun c' hc' => by linarith [key c c' hc hc']
    linarith
  linarith

/-! ### Trees -/

open Classical in
/-- The characteristic function of a property of finite sequences. -/
noncomputable def ind (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R]
    [IReal V R] (T : IFun V (Str V X) Prop) : IFun V (Str V X) R :=
  ⟨fun s => if T s then 1 else 0, by internal⟩

lemma ind_pos {T : IFun V (Str V X) Prop} {s : Str V X} (h : T s) : ind R T s = 1 := by
  simp [ind, h]

lemma ind_neg {T : IFun V (Str V X) Prop} {s : Str V X} (h : ¬ T s) : ind R T s = 0 := by
  simp [ind, h]

lemma ind_nonneg (T : IFun V (Str V X) Prop) (s : Str V X) : 0 ≤ ind R T s := by
  by_cases h : T s
  · rw [ind_pos h]; exact zero_le_one
  · rw [ind_neg h]

lemma ind_le_one (T : IFun V (Str V X) Prop) (s : Str V X) : ind R T s ≤ 1 := by
  by_cases h : T s
  · rw [ind_pos h]
  · rw [ind_neg h]; exact zero_le_one

/-- `T` is closed under initial segments. -/
def IsTree (T : IFun V (Str V X) Prop) : Prop := ∀ s x, T (s ⌢ x) → T s

variable {T : IFun V (Str V X) Prop}

lemma Ex_ind_succ_le (hκ : IsKer κ) (hT : IsTree T) (k : N V) (h : Str V X) :
    Ex κ (ind R T) (k + 1) h ≤ Ex κ (ind R T) k h := by
  rw [Ex_add]
  refine Ex_mono hκ (fun s => ?_) k h
  rw [Ex_one]
  by_cases hs : T s
  · rw [ind_pos hs, ← hκ.sum_one s]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hκ.nonneg _ _) (ind_le_one _ _)
  · simp only [ind_neg fun h' => hs (hT _ _ h'), mul_zero, Finset.sum_const_zero]
    exact ind_nonneg _ _

/-- The weight of a tree decreases with the level. -/
lemma Ex_ind_anti (hκ : IsKer κ) (hT : IsTree T) {k l : N V} (hkl : k ≤ l) (h : Str V X) :
    Ex κ (ind R T) l h ≤ Ex κ (ind R T) k h := by
  obtain ⟨d, rfl⟩ := hkl
  induction d using N.ind with
  | hP => internal
  | zero => simp
  | succ d ih => rw [← add_assoc]; exact (Ex_ind_succ_le hκ hT _ h).trans ih

/-- The limit of the weights of the levels of `T` above `h`. -/
noncomputable def lim (κ : IFun V (Str V X × X) R) (T : IFun V (Str V X) Prop) :
    IFun V (Str V X) R :=
  ⟨fun h => iinf fun r => ∃ k, r = Ex κ (ind R T) k h, by internal⟩

lemma lim_spec (hκ : IsKer κ) (T : IFun V (Str V X) Prop) (h : Str V X) :
    (∀ k, lim κ T h ≤ Ex κ (ind R T) k h) ∧
      ∀ b, (∀ k, b ≤ Ex κ (ind R T) k h) → b ≤ lim κ T h := by
  obtain ⟨h₁, h₂⟩ := iinf_spec (V := V) (P := fun r => ∃ k, r = Ex κ (ind R T) k h) (by internal)
    ⟨_, 0, rfl⟩ ⟨0, by rintro _ ⟨k, rfl⟩; exact Ex_nonneg hκ (ind_nonneg T) k h⟩
  exact ⟨fun k => h₁ _ ⟨k, rfl⟩, fun b hb => h₂ b (by rintro _ ⟨k, rfl⟩; exact hb k)⟩

lemma lim_nonneg (hκ : IsKer κ) (T : IFun V (Str V X) Prop) (h : Str V X) : 0 ≤ lim κ T h :=
  (lim_spec hκ T h).2 0 fun k => Ex_nonneg hκ (ind_nonneg T) k h

lemma lim_le_ind (hκ : IsKer κ) (T : IFun V (Str V X) Prop) (h : Str V X) :
    lim κ T h ≤ ind R T h := by
  have := (lim_spec hκ T h).1 0
  rwa [Ex_zero] at this

lemma exists_Ex_lt_lim (hκ : IsKer κ) (T : IFun V (Str V X) Prop) (h : Str V X) {ε : R}
    (hε : 0 < ε) : ∃ k, Ex κ (ind R T) k h < lim κ T h + ε := by
  by_contra hn
  push Not at hn
  linarith [(lim_spec hκ T h).2 _ hn]

/-- The limit satisfies the averaging identity. -/
lemma lim_eq_sum (hκ : IsKer κ) (hT : IsTree T) (s : Str V X) :
    lim κ T s = ∑ x, κ (s, x) * lim κ T (s ⌢ x) := by
  classical
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    -- one level that is good for the finitely many successors
    have : ∀ F : Finset X, ∃ k, ∀ x ∈ F, Ex κ (ind R T) k (s ⌢ x) ≤ lim κ T (s ⌢ x) + ε := by
      intro F
      induction F using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a F _ ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨l, hl⟩ := exists_Ex_lt_lim hκ T (s ⌢ a) hε
        refine ⟨max k l, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (Ex_ind_anti hκ hT (le_max_right _ _) _).trans hl.le
        · exact (Ex_ind_anti hκ hT (le_max_left _ _) _).trans (hk x hx)
    obtain ⟨k, hk⟩ := this Finset.univ
    calc lim κ T s ≤ Ex κ (ind R T) (k + 1) s := (lim_spec hκ T s).1 _
      _ = ∑ x, κ (s, x) * Ex κ (ind R T) k (s ⌢ x) := Ex_succ _ _ _ _
      _ ≤ ∑ x, κ (s, x) * (lim κ T (s ⌢ x) + ε) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hk x (Finset.mem_univ _)) (hκ.nonneg _ _)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hκ.sum_one, one_mul]
  · refine (lim_spec hκ T s).2 _ fun k => ?_
    refine le_trans ?_ (Ex_ind_succ_le hκ hT k s)
    rw [Ex_succ]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ((lim_spec hκ T _).1 k) (hκ.nonneg _ _)

lemma lim_isCert (hκ : IsKer κ) (hT : IsTree T) (h : Str V X)
    (hA : ∀ z, res z h.len = h → (∀ m, h.len ≤ m → T (res z m)) → A z) :
    IsCert κ A h (lim κ T) where
  nonneg := lim_nonneg hκ T
  le_one s := (lim_le_ind hκ T s).trans (ind_le_one T s)
  sub s _ := (lim_eq_sum hκ hT s).le
  good z hz hp := hA z hz fun m hm => by
    by_contra hn
    have := (hp m hm).trans_le (lim_le_ind hκ T _)
    rw [ind_neg hn] at this
    exact lt_irrefl _ this

/-- A tree closed under initial segments all of whose levels have weight at least `r`, and all of
whose branches lie in `A`, shows that `A` has inner weight at least `r`. Branches that use a move of
probability zero may be disregarded. -/
theorem le_iw_of_tree (hκ : IsKer κ) (hT : IsTree T)
    (hA : ∀ z, (∀ m, T (res z m)) → (∀ m, κ (res z m, z m) ≠ 0) → A z) {r : R}
    (hr : ∀ k, r ≤ Ex κ (ind R T) k Str.nil) : r ≤ iw κ A Str.nil := by
  -- `T'` consists of the sequences in `T` all of whose moves have nonzero probability
  let P : IFun V (Str V X) Prop :=
    ⟨fun s => srec True ⟨fun p => p.2 ∧ κ p.1 ≠ 0, by internal⟩ s, by internal⟩
  have P_nil : P Str.nil := by simp [P]
  have P_snoc : ∀ s x, P (s ⌢ x) ↔ P s ∧ κ (s, x) ≠ 0 := fun s x => by simp [P]
  let T' : IFun V (Str V X) Prop := ⟨fun s => P s ∧ T s, by internal⟩
  have hT' : IsTree T' := fun s x h => ⟨((P_snoc s x).1 h.1).1, hT s x h.2⟩
  have hE : ∀ k, Ex κ (ind R T') k Str.nil = Ex κ (ind R T) k Str.nil := fun k =>
    Ex_congr_of hκ P (fun s x hs hx => (P_snoc s x).2 ⟨hs, hx⟩) P_nil fun s hs _ => by
      by_cases h : T s
      · rw [ind_pos h, ind_pos (T := T') ⟨hs, h⟩]
      · rw [ind_neg h, ind_neg (T := T') fun h' => h h'.2]
  have hc : IsCert κ A Str.nil (lim κ T') := lim_isCert hκ hT' _ fun z _ hz =>
    hA z (fun m => (hz m (by simp)).2) fun m =>
      ((P_snoc _ _).1 (res_succ z m ▸ (hz (m + 1) (by simp)).1)).2
  exact ((lim_spec hκ T' _).2 r fun k => (hE k).symm ▸ hr k).trans hc.le_iw

/-! ### Pruning a certificate -/

/-- The sequences all of whose initial segments have a positive value under `c`. -/
noncomputable def posTree (c : IFun V (Str V X) R) : IFun V (Str V X) Prop :=
  ⟨fun s => srec (0 < c Str.nil) ⟨fun p => p.2 ∧ 0 < c (p.1.1 ⌢ p.1.2), by internal⟩ s,
    by internal⟩

@[simp] lemma posTree_nil : posTree c Str.nil ↔ 0 < c Str.nil := by simp [posTree]

@[simp] lemma posTree_snoc (s : Str V X) (x : X) :
    posTree c (s ⌢ x) ↔ posTree c s ∧ 0 < c (s ⌢ x) := by simp [posTree]

lemma posTree_pos {s : Str V X} (h : posTree c s) : 0 < c s := by
  induction s using Str.ind with
  | hP => internal
  | nil => exact posTree_nil.1 h
  | snoc s x _ => exact ((posTree_snoc s x).1 h).2

lemma posTree_isTree (c : IFun V (Str V X) R) : IsTree (posTree c) :=
  fun s x h => ((posTree_snoc s x).1 h).1

lemma posTree_res {z : Seq V X} (h : ∀ m, posTree c (res z m)) (m : N V) : 0 < c (res z m) :=
  posTree_pos (h m)

/-- The value of a certificate at the start is at most the weight of each level of its tree of
positive values. -/
lemma IsCert.le_Ex_posTree (hκ : IsKer κ) (hc : IsCert κ A Str.nil c) (k : N V) :
    c Str.nil ≤ Ex κ (ind R (posTree c)) k Str.nil := by
  rcases (hc.nonneg Str.nil).eq_or_lt with h0 | h0
  · rw [← h0]; exact Ex_nonneg hκ (ind_nonneg _) _ _
  have key : ∀ k : N V, ∀ s, posTree c s → c s ≤ Ex κ (ind R (posTree c)) k s := by
    intro k
    induction k using N.ind with
    | hP => internal
    | zero => intro s hs; rw [Ex_zero, ind_pos hs]; exact hc.le_one s
    | succ k ih =>
      intro s hs
      rw [Ex_succ]
      refine (hc.sub s (by simp)).trans (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left ?_ (hκ.nonneg _ _))
      rcases (hc.nonneg (s ⌢ x)).eq_or_lt with h' | h'
      · rw [← h']; exact Ex_nonneg hκ (ind_nonneg _) _ _
      · exact ih _ ((posTree_snoc s x).2 ⟨hs, h'⟩)
  exact key k _ (posTree_nil.2 h0)

end Blackwell
