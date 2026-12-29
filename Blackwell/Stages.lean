import Blackwell.Plays

/-!
# Games played in stages

The proof uses an auxiliary binary game that is played in stages. Stage `n` consists of `L(n)`
*coding rounds*, in which only the bits of player I are read, and one *selection round*, in which
only the bit of player II is read. The number `c ≤ L(n)` of ones written by I in the coding rounds
is the announcement of I. The bits selected by II form a sequence `s`. At the end of the stage a
state is updated by `upd(s, c, b, state)`, where `b` is the selected bit. All bits are visible to
both players.

The main results concern a fixed behavioral strategy of I, tested against *prescribed* selections:
player II selects the entries of a given sequence `x`, whatever I does, and writes zeros in the
coding rounds.

* `StageGame.exists_mean`: the mean of a function of the state after `|s|` stages, when `s` is
  prescribed, is one internal function of `s`, and it inherits averaging inequalities which hold for
  each single update. This is the device of testing one strategy against prescribed outcomes; see
  E. Shmaya, *Many inspections are manipulable*.
* `StageGame.iw_le_of_mean`: a bound for the means along `x` gives a bound for the inner weight of
  any set that contains no play in which `x` is selected and the state stays alive.
-/

universe u v w

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The rules of a game in stages with states in `S`. -/
structure StageGame (S : Type w) [ICode V S] where
  /-- The number of coding rounds of each stage. -/
  L : IFun V (N V) (N V)
  /-- The new state, given the bits selected before, the code, the selected bit and the state. -/
  upd : IFun V (Str V Bool × N V × Bool × S) S
  /-- The state at the beginning. -/
  init : S

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {S : Type w} [ICode V S] [Inhabited S]

/-- The sequence `s` is an initial segment of `x`. -/
def Pre {X : Type*} [ICode V X] (s : Str V X) (x : Seq V X) : Prop := res x s.len = s

lemma Internal.pre {X : Type*} [ICode V X] {α : Type*} [ICode V α] {s : α → Str V X}
    {x : α → Seq V X} (hs : Internal V s) (hx : Internal V x) :
    Internal V fun i => Pre (s i) (x i) := by unfold Pre; internal

attribute [internal] Internal.pre

namespace StageGame

variable (G : StageGame V S)

open Classical in
/-- One round. The components are: the history at the start of the current stage, the selected bits,
the number of rounds played in the stage, the code so far, and the state. -/
noncomputable def step : IFun V ((Str V (Bool × Bool) × (Bool × Bool)) ×
    (Str V (Bool × Bool) × Str V Bool × N V × N V × S))
    (Str V (Bool × Bool) × Str V Bool × N V × N V × S) :=
  ⟨fun p => if p.2.2.2.1 < G.L p.2.2.1.len
    then (p.2.1, p.2.2.1, p.2.2.2.1 + 1, p.2.2.2.2.1 + (if p.1.2.1 = true then 1 else 0),
      p.2.2.2.2.2)
    else (p.1.1 ⌢ p.1.2, p.2.2.1 ⌢ p.1.2.2, 0, 0,
      G.upd (p.2.2.1, p.2.2.2.2.1, p.1.2.2, p.2.2.2.2.2)), by internal⟩

/-- The position reached after a history. -/
noncomputable def pos (h : Str V (Bool × Bool)) :
    Str V (Bool × Bool) × Str V Bool × N V × N V × S :=
  srec (Str.nil, Str.nil, 0, 0, G.init) G.step h

/-- The history at the start of the current stage. -/
noncomputable def start (h : Str V (Bool × Bool)) : Str V (Bool × Bool) := (G.pos h).1
/-- The bits selected so far. -/
noncomputable def sel (h : Str V (Bool × Bool)) : Str V Bool := (G.pos h).2.1
/-- The number of rounds played in the current stage. -/
noncomputable def rnd (h : Str V (Bool × Bool)) : N V := (G.pos h).2.2.1
/-- The number of ones written by I in the current stage. -/
noncomputable def cod (h : Str V (Bool × Bool)) : N V := (G.pos h).2.2.2.1
/-- The state after the last completed stage. -/
noncomputable def st (h : Str V (Bool × Bool)) : S := (G.pos h).2.2.2.2

section
variable {α : Type*} [ICode V α] {f : α → Str V (Bool × Bool)}

lemma _root_.Blackwell.Internal.sgPos (hf : Internal V f) : Internal V fun x => G.pos (f x) := by
  unfold pos; internal

attribute [internal] Internal.sgPos

lemma _root_.Blackwell.Internal.sgStart (hf : Internal V f) :
    Internal V fun x => G.start (f x) := by unfold start; internal
lemma _root_.Blackwell.Internal.sgSel (hf : Internal V f) :
    Internal V fun x => G.sel (f x) := by unfold sel; internal
lemma _root_.Blackwell.Internal.sgRnd (hf : Internal V f) :
    Internal V fun x => G.rnd (f x) := by unfold rnd; internal
lemma _root_.Blackwell.Internal.sgCod (hf : Internal V f) :
    Internal V fun x => G.cod (f x) := by unfold cod; internal
lemma _root_.Blackwell.Internal.sgSt (hf : Internal V f) :
    Internal V fun x => G.st (f x) := by unfold st; internal

attribute [internal] Internal.sgStart Internal.sgSel Internal.sgRnd Internal.sgCod Internal.sgSt
end

@[simp] lemma start_nil : G.start Str.nil = Str.nil := by simp [start, pos]
@[simp] lemma sel_nil : G.sel Str.nil = Str.nil := by simp [sel, pos]
@[simp] lemma rnd_nil : G.rnd Str.nil = 0 := by simp [rnd, pos]
@[simp] lemma cod_nil : G.cod Str.nil = 0 := by simp [cod, pos]
@[simp] lemma st_nil : G.st Str.nil = G.init := by simp [st, pos]

/-- `h` is a history in the coding rounds of a stage. -/
def Coding (h : Str V (Bool × Bool)) : Prop := G.rnd h < G.L (G.sel h).len

lemma _root_.Blackwell.Internal.sgCoding {α : Type*} [ICode V α] {f : α → Str V (Bool × Bool)}
    (hf : Internal V f) : Internal V fun x => G.Coding (f x) := by unfold Coding; internal

attribute [internal] Internal.sgCoding

variable {G} {h : Str V (Bool × Bool)}

lemma pos_snoc (x : Bool × Bool) : G.pos (h ⌢ x) = G.step ((h, x), G.pos h) := by
  conv_lhs => unfold pos
  rw [srec_snoc]; rfl

open Classical in
lemma pos_coding (hh : G.Coding h) (x : Bool × Bool) : G.pos (h ⌢ x) =
    (G.start h, G.sel h, G.rnd h + 1, G.cod h + (if x.1 = true then 1 else 0), G.st h) := by
  have hh' : (G.pos h).2.2.1 < G.L (G.pos h).2.1.len := hh
  rw [pos_snoc]
  simp only [step, IFun.coe_mk, hh', ite_true]
  rfl

lemma pos_select (hh : ¬ G.Coding h) (x : Bool × Bool) : G.pos (h ⌢ x) =
    (h ⌢ x, G.sel h ⌢ x.2, 0, 0, G.upd (G.sel h, G.cod h, x.2, G.st h)) := by
  have hh' : ¬ (G.pos h).2.2.1 < G.L (G.pos h).2.1.len := hh
  rw [pos_snoc]
  simp only [step, IFun.coe_mk, hh', ite_false]
  rfl

section
variable (hh : G.Coding h) (x : Bool × Bool)
include hh
lemma start_coding : G.start (h ⌢ x) = G.start h := by rw [start, pos_coding hh]
lemma sel_coding : G.sel (h ⌢ x) = G.sel h := by rw [sel, pos_coding hh]
lemma rnd_coding : G.rnd (h ⌢ x) = G.rnd h + 1 := by rw [rnd, pos_coding hh]
open Classical in
lemma cod_coding : G.cod (h ⌢ x) = G.cod h + (if x.1 = true then 1 else 0) := by
  rw [cod, pos_coding hh]
lemma st_coding : G.st (h ⌢ x) = G.st h := by rw [st, pos_coding hh]
end

section
variable (hh : ¬ G.Coding h) (x : Bool × Bool)
include hh
lemma start_select : G.start (h ⌢ x) = h ⌢ x := by rw [start, pos_select hh]
lemma sel_select : G.sel (h ⌢ x) = G.sel h ⌢ x.2 := by rw [sel, pos_select hh]
lemma rnd_select : G.rnd (h ⌢ x) = 0 := by rw [rnd, pos_select hh]
lemma cod_select : G.cod (h ⌢ x) = 0 := by rw [cod, pos_select hh]
lemma st_select : G.st (h ⌢ x) = G.upd (G.sel h, G.cod h, x.2, G.st h) := by
  rw [st, pos_select hh]
end

/-! ### Times -/

variable (G) in
/-- The number of rounds of the first `n` stages. -/
noncomputable def tm (n : N V) : N V := nrec 0 ⟨fun p => p.2 + G.L p.1 + 1, by internal⟩ n

lemma _root_.Blackwell.Internal.sgTm {α : Type*} [ICode V α] {f : α → N V} (hf : Internal V f) :
    Internal V fun x => G.tm (f x) := by unfold tm; internal

attribute [internal] Internal.sgTm

@[simp] lemma tm_zero : G.tm 0 = 0 := nrec_zero

lemma tm_succ (n : N V) : G.tm (n + 1) = G.tm n + G.L n + 1 := by
  unfold tm; rw [← N.succ_eq, nrec_succ]; rfl

lemma tm_le {m n : N V} (h : m < n) : G.tm m + G.L m + 1 ≤ G.tm n := by
  obtain ⟨d, rfl⟩ := N.lt_iff_add_one_le.1 h
  induction d using N.ind with
  | hP => internal
  | zero => rw [add_zero, tm_succ]
  | succ d ih =>
    rw [← add_assoc, tm_succ]
    exact (ih (lt_of_lt_of_le (N.lt_add_one' m) le_self_add)).trans
      (le_self_add.trans le_self_add)

lemma le_tm (n : N V) : n ≤ G.tm n := by
  induction n using N.ind with
  | hP => internal
  | zero => simp
  | succ n ih => rw [tm_succ]; exact add_le_add_left (ih.trans le_self_add) 1

/-- The length of a history determines the stage and the round within the stage. -/
lemma time (h : Str V (Bool × Bool)) :
    h.len = G.tm (G.sel h).len + G.rnd h ∧ G.rnd h ≤ G.L (G.sel h).len := by
  induction h using Str.ind with
  | hP => internal
  | nil => simp
  | snoc h x ih =>
    by_cases hh : G.Coding h
    · rw [sel_coding hh, rnd_coding hh, Str.len_snoc, ih.1, add_assoc]
      exact ⟨rfl, N.lt_iff_add_one_le.1 hh⟩
    · have : G.rnd h = G.L (G.sel h).len := le_antisymm ih.2 (not_lt.1 hh)
      rw [sel_select hh, rnd_select hh, Str.len_snoc, Str.len_snoc, ih.1, this, tm_succ, add_zero]
      exact ⟨rfl, zero_le⟩

lemma time_unique {n i : N V} (hh : h.len = G.tm n + i) (hi : i ≤ G.L n) :
    (G.sel h).len = n ∧ G.rnd h = i := by
  obtain ⟨h₁, h₂⟩ := G.time h
  have : (G.sel h).len = n := by
    rcases lt_trichotomy (G.sel h).len n with h' | h' | h'
    · have := tm_le (G := G) h'
      have h₃ : h.len < G.tm n := by
        rw [h₁]
        exact lt_of_lt_of_le (N.lt_add_one_iff'.2 (add_le_add_right h₂ _)) this
      exact absurd h₃ (not_lt.2 (hh ▸ le_self_add))
    · exact h'
    · have := tm_le (G := G) h'
      have h₃ : h.len < G.tm (G.sel h).len := by
        rw [hh]
        exact lt_of_lt_of_le (N.lt_add_one_iff'.2 (add_le_add_right hi _)) this
      exact absurd h₃ (not_lt.2 (h₁ ▸ le_self_add))
  refine ⟨this, ?_⟩
  rw [this, hh] at h₁
  exact (add_left_cancel h₁).symm

/-- After `n` complete stages exactly `n` bits have been selected. -/
lemma len_sel_tm {n : N V} (hh : h.len = G.tm n) : (G.sel h).len = n ∧ G.rnd h = 0 :=
  time_unique (by rw [hh, add_zero]) zero_le

/-- A property of the selected bits and the state that holds at the beginning and is preserved by
updates holds after every history. -/
lemma reach {I : IFun V (Str V Bool × S) Prop} (h₀ : I (Str.nil, G.init))
    (hI : ∀ s c b x, I (s, x) → c ≤ G.L s.len → I (s ⌢ b, G.upd (s, c, b, x)))
    (h : Str V (Bool × Bool)) : I (G.sel h, G.st h) ∧ G.cod h ≤ G.rnd h := by
  induction h using Str.ind with
  | hP => internal
  | nil => simpa using h₀
  | snoc h x ih =>
    by_cases hh : G.Coding h
    · rw [sel_coding hh, st_coding hh, cod_coding hh, rnd_coding hh]
      refine ⟨ih.1, add_le_add ih.2 ?_⟩
      split_ifs
      · exact le_rfl
      · exact zero_le
    · rw [sel_select hh, st_select hh, cod_select hh, rnd_select hh]
      exact ⟨hI _ _ _ _ ih.1 (ih.2.trans (G.time h).2), le_rfl⟩

lemma cod_le (h : Str V (Bool × Bool)) : G.cod h ≤ G.rnd h :=
  (reach (G := G) (I := (⟨fun _ => True, by internal⟩ : IFun V (Str V Bool × S) Prop)) trivial
    (fun _ _ _ _ _ _ => trivial) h).2

/-- Every stage ends: for each `n` there is a round after which exactly `n` bits are selected. -/
lemma exists_len_sel (z : Seq V (Bool × Bool)) (n : N V) :
    (G.sel (res z (G.tm n))).len = n := (len_sel_tm (by rw [len_res])).1

/-! ### Prescribed selections -/

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]

open Classical in
variable (G) in
/-- The strategy of II that selects the entries of `x` and writes zeros in the coding rounds. -/
noncomputable def presc (x : Seq V Bool) : IFun V (Str V (Bool × Bool)) Bool :=
  ⟨fun h => if G.Coding h then false else x (G.sel h).len, by internal⟩

lemma _root_.Blackwell.Internal.sgPresc {α : Type*} [ICode V α] {f : α → Seq V Bool}
    (hf : Internal V f) : Internal V fun x => G.presc (f x) := by
  classical
  unfold presc; internal

attribute [internal] Internal.sgPresc

lemma presc_coding (x : Seq V Bool) (hh : G.Coding h) : G.presc x h = false := by
  classical
  simp [presc, hh]

lemma presc_select (x : Seq V Bool) (hh : ¬ G.Coding h) : G.presc x h = x (G.sel h).len := by
  classical
  simp [presc, hh]

variable (α : IFun V (Str V (Bool × Bool) × Bool) R)

variable (G) in
/-- The play of `α` against the prescribed selections `x`. -/
noncomputable def testKer (x : Seq V Bool) : IFun V (Str V (Bool × Bool) × (Bool × Bool)) R :=
  pairKer α (pureB R (G.presc x))

lemma _root_.Blackwell.Internal.sgTestKer {γ : Type*} [ICode V γ] {f : γ → Seq V Bool}
    (hf : Internal V f) : Internal V fun x => G.testKer α (f x) := by
  classical
  unfold testKer pairKer pureB; internal

attribute [internal] Internal.sgTestKer

variable {α}

lemma testKer_isKer (hα : IsBeh α) (x : Seq V Bool) : IsKer (G.testKer α x) :=
  pairKer_isKer hα (pureB_isBeh _)

lemma snd_of_testKer {x : Seq V Bool} {p : Bool × Bool} (hp : G.testKer α x (h, p) ≠ 0) :
    p.2 = G.presc x h := by
  refine eq_of_pureB_ne_zero (R := R) (r := G.presc x) fun h' => hp ?_
  rw [testKer, pairKer_apply, h', mul_zero]

/-- Against prescribed selections `x`, the selected bits form an initial segment of `x`. -/
lemma pre_snoc {x : Seq V Bool} (hh : Pre (G.sel h) x) {p : Bool × Bool}
    (hp : p.2 = G.presc x h) : Pre (G.sel (h ⌢ p)) x := by
  by_cases hc : G.Coding h
  · rwa [sel_coding hc]
  · rw [presc_select x hc] at hp
    unfold Pre at hh ⊢
    rw [sel_select hc, Str.len_snoc, res_succ, hh, hp]

variable (G α) in
/-- The mean of `f(state)` after `n` stages. -/
noncomputable def mean (f : IFun V S R) (x : Seq V Bool) (n : N V) : R :=
  Ex (G.testKer α x) ⟨fun h => f (G.st h), by internal⟩ (G.tm n) Str.nil

variable (G α) in
/-- The mean of the updated state if the bit `a` is selected in stage `n`. -/
noncomputable def meanSel (f : IFun V S R) (x : Seq V Bool) (n : N V) (a : Bool) : R :=
  Ex (G.testKer α x) ⟨fun h => f (G.upd (G.sel h, G.cod h, a, G.st h)), by internal⟩
    (G.tm n + G.L n) Str.nil

lemma coding_of_len {n i : N V} (hh : h.len = G.tm n + i) (hi : i < G.L n) : G.Coding h := by
  obtain ⟨h₁, h₂⟩ := time_unique hh hi.le
  unfold Coding; rwa [h₁, h₂]

lemma not_coding_of_len {n : N V} (hh : h.len = G.tm n + G.L n) : ¬ G.Coding h := by
  obtain ⟨h₁, h₂⟩ := time_unique hh le_rfl
  unfold Coding; rw [h₁, h₂]; exact lt_irrefl _

/-- The state does not change in coding rounds. -/
lemma mean_coding (hα : IsBeh α) (f : IFun V S R) (x : Seq V Bool) (n : N V) :
    ∀ i, i ≤ G.L n → Ex (G.testKer α x) ⟨fun h => f (G.st h), by internal⟩ (G.tm n + i) Str.nil =
      G.mean α f x n := by
  intro i
  have hκ := testKer_isKer (G := G) hα x
  induction i using N.ind with
  | hP => internal
  | zero => intro _; rw [add_zero]; rfl
  | succ i ih =>
    intro hi
    have hi' := N.lt_iff_add_one_le.2 hi
    rw [← ih hi'.le, ← add_assoc, Ex_add]
    refine Ex_congr_of hκ ⟨fun _ => True, by internal⟩ (fun _ _ _ _ => trivial) trivial
      fun h _ hh => ?_
    rw [Str.len_nil, zero_add] at hh
    have hc := coding_of_len hh hi'
    rw [Ex_one]
    simp only [IFun.coe_mk, st_coding hc, ← Finset.sum_mul, hκ.sum_one, one_mul]

/-- After the selection round of stage `n` the state is updated with the prescribed bit. -/
lemma mean_succ (hα : IsBeh α) (f : IFun V S R) (x : Seq V Bool) (n : N V) :
    G.mean α f x (n + 1) = G.meanSel α f x n (x n) := by
  have hκ := testKer_isKer (G := G) hα x
  unfold mean meanSel
  rw [tm_succ, Ex_add]
  refine Ex_congr_of hκ ⟨fun _ => True, by internal⟩ (fun _ _ _ _ => trivial) trivial
    fun h _ hh => ?_
  rw [Str.len_nil, zero_add] at hh
  have hc := not_coding_of_len hh
  rw [Ex_one, IFun.coe_mk, ← one_mul (f _), ← hκ.sum_one h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : G.testKer α x (h, p) = 0
  · rw [hp, zero_mul, zero_mul]
  · change G.testKer α x (h, p) * f (G.st (h ⌢ p)) = _
    rw [st_select hc, snd_of_testKer hp, presc_select x hc, (time_unique hh le_rfl).1]

/-- The means depend only on the bits prescribed before. -/
lemma testKer_congr {x y : Seq V Bool} {n : N V} (hxy : ∀ i < n, x i = y i)
    (hh : h.len < G.tm n + G.L n) (p : Bool × Bool) :
    G.testKer α x (h, p) = G.testKer α y (h, p) := by
  have : G.presc x h = G.presc y h := by
    by_cases hc : G.Coding h
    · rw [presc_coding x hc, presc_coding y hc]
    · rw [presc_select x hc, presc_select y hc]
      refine hxy _ (not_le.1 fun hn => ?_)
      obtain ⟨h₁, h₂⟩ := G.time h
      have h₃ : G.rnd h = G.L (G.sel h).len := le_antisymm h₂ (not_lt.1 hc)
      rcases hn.eq_or_lt with hn | hn
      · rw [h₁, h₃, ← hn] at hh; exact lt_irrefl _ hh
      · have := (N.lt_add_one' _).trans_le (tm_le (G := G) hn)
        rw [h₁] at hh
        exact absurd (hh.trans this) (not_lt.2 le_self_add)
  simp only [testKer, pairKer_apply, pureB_apply, this]

lemma mean_congr {x y : Seq V Bool} {n : N V} (hxy : ∀ i < n, x i = y i) (f : IFun V S R) :
    G.mean α f x n = G.mean α f y n :=
  Ex_congr_ker fun s p _ hs => testKer_congr hxy
    (lt_of_lt_of_le (by simpa using hs) le_self_add) p

lemma meanSel_congr {x y : Seq V Bool} {n : N V} (hxy : ∀ i < n, x i = y i) (f : IFun V S R)
    (a : Bool) : G.meanSel α f x n a = G.meanSel α f y n a :=
  Ex_congr_ker fun s p _ hs => testKer_congr hxy (by simpa using hs) p

/-- **Testing one strategy against prescribed selections.** The mean of `f(state)` after `|s|`
stages, when the bits `s` are prescribed, is one internal function `Mn` of `s`. An inequality
between `f(state)` and the average of `f` over the two possible updates, valid for all states that
can occur after `s`, is inherited by `Mn`. -/
theorem exists_mean {I : IFun V (Str V Bool × S) Prop} (h₀ : I (Str.nil, G.init))
    (hI : ∀ s c b x, I (s, x) → c ≤ G.L s.len → I (s ⌢ b, G.upd (s, c, b, x)))
    (hα : IsBeh α) (f : IFun V S R) :
    ∃ Mn : IFun V (Str V Bool) R, Mn Str.nil = f G.init ∧
      (∀ x n, G.mean α f x n = Mn (res x n)) ∧
      ∀ (s : Str V Bool) (p₀ p₁ : R), 0 ≤ p₀ → 0 ≤ p₁ → p₀ + p₁ = 1 →
        (∀ c x, c ≤ G.L s.len → I (s, x) →
          p₀ * f (G.upd (s, c, false, x)) + p₁ * f (G.upd (s, c, true, x)) ≤ f x) →
        p₀ * Mn (s ⌢ false) + p₁ * Mn (s ⌢ true) ≤ Mn s := by
  have hM : ∀ x n, G.mean α f x n = G.mean α f (pad (res x n)) (res x n).len := fun x n => by
    rw [len_res]; exact mean_congr (fun i hi => (pad_res hi).symm) f
  refine ⟨⟨fun s => G.mean α f (pad s) s.len, by unfold mean; internal⟩, ?_, hM, ?_⟩
  · simp only [IFun.coe_mk, Str.len_nil, mean, tm_zero, Ex_zero, st_nil]
  · intro s p₀ p₁ hp₀ hp₁ hp hf
    have hκ := testKer_isKer (G := G) hα (pad s)
    have key : ∀ a, G.mean α f (pad (s ⌢ a)) (s ⌢ a).len = G.meanSel α f (pad s) s.len a :=
      fun a => by
        rw [Str.len_snoc, mean_succ hα, pad_snoc, ite_eq_left rfl]
        exact meanSel_congr (fun i hi => by rw [pad_snoc, ite_eq_right hi.ne]) f a
    simp only [IFun.coe_mk, key]
    rw [← mean_coding hα f (pad s) s.len _ le_rfl]
    unfold meanSel
    rw [← Ex_linear (G := ⟨fun h => p₀ * f (G.upd (G.sel h, G.cod h, false, G.st h)) +
      p₁ * f (G.upd (G.sel h, G.cod h, true, G.st h)), by internal⟩) p₀ p₁ (fun _ => rfl)]
    refine Ex_mono_of hκ ⟨fun h => Pre (G.sel h) (pad s), by internal⟩
      (fun h p hh hp => pre_snoc hh (snd_of_testKer hp)) (by simp [Pre]) fun h hh hl => ?_
    rw [Str.len_nil, zero_add] at hl
    have hs : G.sel h = s := by
      have h₁ : Pre (G.sel h) (pad s) := hh
      unfold Pre at h₁
      rw [(time_unique hl le_rfl).1, res_pad] at h₁
      exact h₁.symm
    obtain ⟨h₁, h₂⟩ := reach h₀ hI h
    rw [hs] at h₁
    simp only [IFun.coe_mk, hs]
    exact hf _ _ (h₂.trans (hs ▸ (G.time h).2)) h₁

/-- **From means to inner weights.** Suppose that the mean of `f(state)` stays at most `B` when `x`
is prescribed, and that `1 ≤ θ · f(state)` for states which are not alive. If no play that selects
`x` and stays alive is in `E`, then the inner weight of `E` is at most `θ · B`. -/
theorem iw_le_of_mean {I alive : IFun V (Str V Bool × S) Prop} (h₀ : I (Str.nil, G.init))
    (hI : ∀ s c b x, I (s, x) → c ≤ G.L s.len → I (s ⌢ b, G.upd (s, c, b, x)))
    (hal : ∀ s c b x, I (s, x) → c ≤ G.L s.len → alive (s ⌢ b, G.upd (s, c, b, x)) → alive (s, x))
    (hα : IsBeh α) {f : IFun V S R} {θ B : R} (hθ : 0 ≤ θ)
    (hf : ∀ s x, I (s, x) → 0 ≤ f x ∧ (¬ alive (s, x) → 1 ≤ θ * f x))
    {x : Seq V Bool} (hB : ∀ n, G.mean α f x n ≤ B) {E : SeqSet V (Bool × Bool)}
    (hE : ∀ z, (∀ m, Pre (G.sel (res z m)) x) →
      (∀ m, alive (G.sel (res z m), G.st (res z m))) → ¬ E z) :
    iw (pairKer α (pureB R (G.presc x))) E Str.nil ≤ θ * B := by
  have hκ := testKer_isKer (G := G) hα x
  let T : IFun V (Str V (Bool × Bool)) Prop := ⟨fun h => alive (G.sel h, G.st h), by internal⟩
  have hT : IsTree T := fun h p hp => by
    have hp' : alive (G.sel (h ⌢ p), G.st (h ⌢ p)) := hp
    by_cases hc : G.Coding h
    · rwa [sel_coding hc, st_coding hc] at hp'
    · rw [sel_select hc, st_select hc] at hp'
      obtain ⟨h₁, h₂⟩ := reach h₀ hI h
      exact hal _ _ _ _ h₁ (h₂.trans (G.time h).2) hp'
  have h₁ : 1 - θ * B ≤ iw (G.testKer α x) (compl E) Str.nil := by
    refine le_iw_of_tree hκ hT (fun z hz hz' => hE z (fun m => ?_) hz) fun k => ?_
    · induction m using N.ind with
      | hP => internal
      | zero => simp [Pre]
      | succ m ih => rw [res_succ]; exact pre_snoc ih (snd_of_testKer (hz' m))
    · refine le_trans ?_ (Ex_ind_anti hκ hT (le_tm (G := G) k) _)
      have h₂ : Ex (G.testKer α x) ⟨fun h => 1 - θ * f (G.st h), by internal⟩ (G.tm k) Str.nil =
          1 - θ * G.mean α f x k := by
        rw [Ex_linear (G := ⟨fun h => 1 - θ * f (G.st h), by internal⟩)
          (g := ⟨fun _ => 1, .const _⟩) (g' := ⟨fun h => f (G.st h), by internal⟩) 1 (-θ)
          (fun _ => by simp only [IFun.coe_mk]; ring),
          Ex_const (g := ⟨fun _ => 1, .const _⟩) hκ (b := 1) (fun _ => rfl)]
        unfold mean; ring
      have h₃ := mul_le_mul_of_nonneg_left (hB k) hθ
      refine (by linarith : 1 - θ * B ≤ 1 - θ * G.mean α f x k).trans (h₂ ▸ Ex_mono hκ ?_ _ _)
      intro h
      obtain ⟨h₄, h₅⟩ := hf _ _ (reach h₀ hI h).1
      by_cases hh : T h
      · rw [ind_pos hh, IFun.coe_mk]; linarith [mul_nonneg hθ h₄]
      · rw [ind_neg hh, IFun.coe_mk]; linarith [h₅ hh]
  have := iw_add_le_one hκ (A := E) (B := compl E) Str.nil fun z hz => hz.2 hz.1
  unfold testKer at h₁ this
  linarith

end StageGame

end Blackwell
