import Blackwell.Plays

/-!
# From bits to natural numbers

If all alternating games on `2^ω` are determined, then so are all alternating games on `ω^ω`. The
proof codes a natural number `r` by the block `1ʳ0`, as in M. Vervoort's dissertation and in
D. A. Martin, I. Neeman and M. Vervoort, *The strength of Blackwell determinacy*.

The bits of a binary play are read as follows. The blocks belong alternately to player I and to
player II. Only the bits written by the owner of the current block are read; the first zero ends the
block. If some block never ends, its owner loses. Otherwise the numbers of ones in the blocks form
an infinite sequence of natural numbers, and this sequence decides the winner.

Let `γ` be a winning strategy for `J` in the binary game. For each sequence `y` of natural numbers
let `J` play by `γ` and let the opponent write the blocks for the entries of `y` that belong to the
opponent. Reading the resulting binary play gives the integer strategy: after the finite sequence
`t`, take the entry in place `|t|` that `J` writes when `y` is any extension of `t`.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {α : Type*} [ICode V α]

/-! ### Reading a binary play -/

/-- The completed numbers and the ones read so far in the current block. -/
noncomputable def decode (s : Str V Bool) : Str V (N V) × N V :=
  srec (Str.nil, 0) ⟨fun p => if turn p.1.1 = turn p.2.1 then
    (if p.1.2 = true then (p.2.1, p.2.2 + 1) else (p.2.1 ⌢ p.2.2, 0)) else p.2, by internal⟩ s

lemma Internal.decode {f : α → Str V Bool} (hf : Internal V f) :
    Internal V fun x => decode (f x) := by unfold Blackwell.decode; internal

attribute [internal] Internal.decode

@[simp] lemma decode_nil : decode (Str.nil : Str V Bool) = (Str.nil, 0) := srec_nil

lemma decode_snoc (s : Str V Bool) (a : Bool) : decode (s ⌢ a) =
    if turn s = turn (decode s).1 then
      (if a = true then ((decode s).1, (decode s).2 + 1) else ((decode s).1 ⌢ (decode s).2, 0))
    else decode s := by
  conv_lhs => unfold decode
  rw [srec_snoc]; rfl

/-- One more bit leaves the completed numbers unchanged or completes one more. -/
lemma decode_step (s : Str V Bool) (a : Bool) : (decode (s ⌢ a)).1 = (decode s).1 ∨
    decode (s ⌢ a) = ((decode s).1 ⌢ (decode s).2, 0) := by
  rw [decode_snoc]
  split_ifs
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl

/-- The completed numbers only grow. -/
lemma decode_mono (z : Seq V Bool) {k l : N V} (hkl : k ≤ l) :
    (decode (res z k)).1.len ≤ (decode (res z l)).1.len ∧
      ((decode (res z k)).1.len = (decode (res z l)).1.len →
        (decode (res z k)).1 = (decode (res z l)).1) := by
  obtain ⟨d, rfl⟩ := hkl
  induction d using N.ind with
  | hP => internal
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, res_succ]
    rcases decode_step (res z (k + d)) (z (k + d)) with h | h
    · rw [h]; exact ih
    · rw [h]
      simp only [Str.len_snoc]
      refine ⟨ih.1.trans (N.lt_add_one' _).le, fun h' => ?_⟩
      exact absurd (h' ▸ ih.1) (not_le.2 (N.lt_add_one' _))

lemma decode_eq_of_len (z : Seq V Bool) {k l : N V}
    (h : (decode (res z k)).1.len = (decode (res z l)).1.len) :
    (decode (res z k)).1 = (decode (res z l)).1 := by
  rcases le_total k l with hkl | hkl
  · exact (decode_mono z hkl).2 h
  · exact ((decode_mono z hkl).2 h.symm).symm

/-- From round `m` on, the current block never ends. -/
def StuckFrom (z : Seq V Bool) (m : N V) : Prop :=
  ∀ k, m ≤ k → (decode (res z k)).1 = (decode (res z m)).1

lemma Internal.stuckFrom {z : α → Seq V Bool} {m : α → N V} (hz : Internal V z)
    (hm : Internal V m) : Internal V fun x => StuckFrom (z x) (m x) := by
  unfold StuckFrom; internal

attribute [internal] Internal.stuckFrom

/-- The winning set for I in the binary game: a block of II never ends, or every block ends and the
sequence of numbers lies in `B`. -/
def binaryGame (B : SeqSet V (N V)) : SeqSet V Bool :=
  ⟨fun z => (∃ m, StuckFrom z m ∧ turn (decode (res z m)).1 = false) ∨
    ((∀ m, ¬ StuckFrom z m) ∧
      ∀ y : Seq V (N V), (∀ m, res y (decode (res z m)).1.len = (decode (res z m)).1) → B y),
    by internal⟩

/-- The set of plays won by `J`, when I wins on `A`. -/
def side {X : Type v} [ICode V X] (J : Bool) (A : SeqSet V X) : SeqSet V X :=
  if J = true then A else compl A

lemma stuck_owner {z : Seq V Bool} {m m' : N V} (h : StuckFrom z m) (h' : StuckFrom z m') :
    (decode (res z m)).1 = (decode (res z m')).1 := by
  rw [← h _ (le_max_left m m'), ← h' _ (le_max_right m m')]

/-- The winner of a binary play is not the owner of an unfinished block. -/
lemma not_stuck_of_side {J : Bool} {B : SeqSet V (N V)} {z : Seq V Bool}
    (hz : side J (binaryGame B) z) {m : N V} (hm : StuckFrom z m) :
    turn (decode (res z m)).1 ≠ J := by
  intro hJ
  cases J with
  | true =>
    rcases (show binaryGame B z from hz) with ⟨m', hm', ht⟩ | ⟨h, -⟩
    · rw [stuck_owner hm hm', ht] at hJ; cases hJ
    · exact h m hm
  | false => exact (show ¬ binaryGame B z from hz) (.inl ⟨m, hm, hJ⟩)

/-- If every block of a binary play ends, its winner also wins the sequence of numbers. -/
lemma side_of_decode {J : Bool} {B : SeqSet V (N V)} {z : Seq V Bool}
    (hz : side J (binaryGame B) z) {y : Seq V (N V)}
    (hy : ∀ n, ∃ m, (decode (res z m)).1 = res y n) : side J B y := by
  have h₁ : ∀ m, res y (decode (res z m)).1.len = (decode (res z m)).1 := fun m => by
    obtain ⟨m', hm'⟩ := hy (decode (res z m)).1.len
    rw [← hm']
    exact decode_eq_of_len z (by rw [hm', len_res])
  have h₂ : ∀ m, ¬ StuckFrom z m := fun m hm => by
    obtain ⟨m', hm'⟩ := hy ((decode (res z m)).1.len + 1)
    have hl : (decode (res z m')).1.len = (decode (res z m)).1.len + 1 := by rw [hm', len_res]
    rcases le_total m m' with h | h
    · rw [hm m' h] at hl; exact (N.lt_add_one' _).ne hl
    · have := (decode_mono z h).1
      rw [hl] at this
      exact absurd this (not_le.2 (N.lt_add_one' _))
  cases J with
  | true =>
    rcases (show binaryGame B z from hz) with ⟨m, hm, -⟩ | ⟨-, h⟩
    · exact absurd hm (h₂ m)
    · exact h y h₁
  | false =>
    intro hB
    refine (show ¬ binaryGame B z from hz) (.inr ⟨h₂, fun y' hy' => ?_⟩)
    have : y' = y := IFun.ext fun i => by
      obtain ⟨m, hm⟩ := hy (i + 1)
      have h := hy' m
      rw [hm, len_res] at h
      exact res_inj h i (N.lt_add_one' i)
    rw [this]; exact hB

/-! ### Playing against a given sequence of numbers -/

variable (J : Bool) (γ : IFun V (Str V Bool) Bool)

open Classical in
/-- The rule by which `J` follows `γ` and the opponent writes the blocks for the entries of `y`. In
a block of `J` the opponent writes zeros. -/
noncomputable def simRule (y : Seq V (N V)) : IFun V (Str V Bool) Bool :=
  ⟨fun s => if turn s = J then γ s else if turn (decode s).1 = J then false else
    if (decode s).2 < y (decode s).1.len then true else false, by internal⟩

open Classical in
lemma simRule_apply (y : Seq V (N V)) (s : Str V Bool) : simRule J γ y s =
    if turn s = J then γ s else if turn (decode s).1 = J then false else
      if (decode s).2 < y (decode s).1.len then true else false := rfl

/-- The binary play given by `simRule`. -/
noncomputable def sim (y : Seq V (N V)) : Seq V Bool := follow (simRule J γ y)

lemma Internal.sim {y : α → Seq V (N V)} (hy : Internal V y) :
    Internal V fun x => sim J γ (y x) := by
  unfold Blackwell.sim simRule; internal

attribute [internal] Internal.sim

variable {J γ}

lemma sim_of_turn {y : Seq V (N V)} {n : N V} (h : turn (res (sim J γ y) n) = J) :
    sim J γ y n = γ (res (sim J γ y) n) := by
  unfold sim at h ⊢
  rw [follow_apply, simRule_apply, ite_eq_left h]

lemma sim_of_owner {y : Seq V (N V)} {n : N V} (h : turn (res (sim J γ y) n) ≠ J)
    (h' : turn (decode (res (sim J γ y) n)).1 = J) : sim J γ y n = false := by
  unfold sim at h h' ⊢
  rw [follow_apply, simRule_apply, ite_eq_right h, ite_eq_left h']

lemma sim_of_opponent {y : Seq V (N V)} {n : N V} (h : turn (res (sim J γ y) n) ≠ J)
    (h' : turn (decode (res (sim J γ y) n)).1 ≠ J) : sim J γ y n = true ↔
      (decode (res (sim J γ y) n)).2 < y (decode (res (sim J γ y) n)).1.len := by
  unfold sim at h h' ⊢
  rw [follow_apply, simRule_apply, ite_eq_right h, ite_eq_right h']
  split_ifs with h₁ <;> simp [h₁]

lemma bool_eq_of_ne {a b c : Bool} (h₁ : a ≠ c) (h₂ : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- In a block of the opponent, the number of ones increases until it reaches the entry of `y`. -/
lemma exists_count {y : Seq V (N V)} {t : Str V (N V)} (ht : turn t ≠ J) {m : N V}
    (hm : decode (res (sim J γ y) m) = (t, 0)) :
    ∀ d, d ≤ y t.len → ∃ k, turn (res (sim J γ y) k) ≠ J ∧ decode (res (sim J γ y) k) = (t, d) := by
  -- a round in which `J` moves does not change the reading
  have skip : ∀ k d, decode (res (sim J γ y) k) = (t, d) →
      ∃ k, turn (res (sim J γ y) k) ≠ J ∧ decode (res (sim J γ y) k) = (t, d) := fun k d hk => by
    by_cases h : turn (res (sim J γ y) k) = J
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [res_succ, turn_snoc, h]; cases J <;> simp
      · rw [res_succ, decode_snoc, hk, h, ite_eq_right (Ne.symm ht)]
    · exact ⟨k, h, hk⟩
  intro d
  induction d using N.ind with
  | hP => internal
  | zero => exact fun _ => skip m 0 hm
  | succ d ih =>
    intro hd
    obtain ⟨k, hk, hk'⟩ := ih ((N.lt_add_one' d).le.trans hd)
    refine skip (k + 1) _ ?_
    have h₁ : sim J γ y k = true := by
      rw [sim_of_opponent hk (by rw [hk']; exact ht), hk']
      exact N.lt_iff_add_one_le.2 hd
    rw [res_succ, decode_snoc, hk', h₁, ite_eq_left (bool_eq_of_ne hk ht)]
    simp

/-- The opponent completes the block for the entry of `y`. -/
lemma exists_opponent_block {y : Seq V (N V)} {t : Str V (N V)} (ht : turn t ≠ J) {m : N V}
    (hm : decode (res (sim J γ y) m) = (t, 0)) :
    ∃ k, decode (res (sim J γ y) k) = (t ⌢ y t.len, 0) := by
  obtain ⟨k, hk, hk'⟩ := exists_count ht hm _ le_rfl
  refine ⟨k + 1, ?_⟩
  have h₁ : sim J γ y k = false := by
    rw [← Bool.not_eq_true, sim_of_opponent hk (by rw [hk']; exact ht), hk']
    exact lt_irrefl _
  rw [res_succ, decode_snoc, hk', h₁, ite_eq_left (bool_eq_of_ne hk ht)]
  simp

/-- If `y` and `y'` agree below `n` and the block in place `n` belongs to `J`, then the simulated
plays agree as long as at most `n` numbers have been completed. -/
lemma sim_local {y y' : Seq V (N V)} {n : N V} (hn : turn (res y n) = J)
    (hy : ∀ i < n, y i = y' i) : ∀ k, (∀ i < k, (decode (res (sim J γ y) i)).1.len ≤ n) →
      res (sim J γ y) k = res (sim J γ y') k := by
  intro k
  induction k using N.ind with
  | hP => internal
  | zero => simp
  | succ k ih =>
    intro hk
    have hk' := ih fun i hi => hk i (hi.trans (N.lt_add_one' k))
    rw [res_succ, res_succ, ← hk']
    congr 1
    by_cases h₁ : turn (res (sim J γ y) k) = J
    · rw [sim_of_turn h₁, sim_of_turn (hk' ▸ h₁), hk']
    by_cases h₂ : turn (decode (res (sim J γ y) k)).1 = J
    · rw [sim_of_owner h₁ h₂, sim_of_owner (hk' ▸ h₁) (hk' ▸ h₂)]
    have h₃ : (decode (res (sim J γ y) k)).1.len < n := by
      refine lt_of_le_of_ne (hk k (N.lt_add_one' k)) fun h => h₂ ?_
      exact (turn_eq_of_len (by rw [h, len_res])).trans hn
    rw [Bool.eq_iff_iff, sim_of_opponent h₁ h₂, sim_of_opponent (hk' ▸ h₁) (hk' ▸ h₂), ← hk',
      hy _ h₃]

/-- The strategy for natural numbers obtained from `γ`: the number that `J` writes in place `|t|`
when the opponent plays the entries of `t`. -/
noncomputable def integerStrategy (J : Bool) (γ : IFun V (Str V Bool) Bool) :
    IFun V (Str V (N V)) (N V) :=
  ⟨fun t => ithe fun r => ∃ m t', t'.len = t.len ∧
    (decode (res (sim J γ (pad t)) m)).1 = t' ⌢ r, by internal⟩

/-- If `γ` wins the binary game, the integer strategy wins the game on natural numbers. -/
theorem integerStrategy_wins {B : SeqSet V (N V)}
    (hγ : ∀ x : Seq V Bool, (∀ n, turn (res x n) = J → x n = γ (res x n)) →
      side J (binaryGame B) x) {y : Seq V (N V)}
    (hy : ∀ n, turn (res y n) = J → y n = integerStrategy J γ (res y n)) : side J B y := by
  have hz : side J (binaryGame B) (sim J γ y) := hγ _ fun n => sim_of_turn
  have key : ∀ n, ∃ m, decode (res (sim J γ y) m) = (res y n, 0) := fun n => by
    induction n using N.ind with
    | hP => internal
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases hn : turn (res y n) = J
      · -- a block of `J`: it ends, since `γ` wins
        have hns : ¬ StuckFrom (sim J γ y) m := fun h =>
          not_stuck_of_side hz h (by rw [hm]; exact hn)
        unfold StuckFrom at hns
        push Not at hns
        obtain ⟨k, ⟨hmk, hk⟩, hk'⟩ := N.exists_least (P := fun k => m ≤ k ∧
          (decode (res (sim J γ y) k)).1 ≠ (decode (res (sim J γ y) m)).1) (by internal) hns
        have hk'' : ∀ i < k, (decode (res (sim J γ y) i)).1.len ≤ n := fun i hi => by
          rcases le_total m i with h | h
          · have := hk' i hi
            push Not at this
            rw [this h, hm, len_res]
          · have := (decode_mono (sim J γ y) h).1
            rwa [hm, len_res] at this
        have hmk' : m ≠ k := fun h => hk (by rw [h])
        rcases N.eq_zero_or_succ k with rfl | ⟨i, rfl⟩
        · exact absurd (le_antisymm hmk zero_le) hmk'
        have hmi : m ≤ i := N.lt_add_one_iff'.1 (lt_of_le_of_ne hmk hmk')
        have hi : (decode (res (sim J γ y) i)).1 = res y n := by
          have := hk' i (N.lt_add_one' i)
          push Not at this
          rw [this hmi, hm]
        have hi' : decode (res (sim J γ y) (i + 1)) =
            (res y n ⌢ (decode (res (sim J γ y) i)).2, 0) := by
          rw [res_succ] at hk ⊢
          rcases decode_step (res (sim J γ y) i) (sim J γ y i) with h | h
          · exact absurd (by rw [h, hi, hm]) hk
          · rw [h, hi]
        -- the same number is read when `y` is replaced by an extension of `y ↾ n`
        have hloc : res (sim J γ y) (i + 1) = res (sim J γ (pad (res y n))) (i + 1) :=
          sim_local hn (fun j hj => (pad_res hj).symm) _ hk''
        have hr : integerStrategy J γ (res y n) = (decode (res (sim J γ y) i)).2 := by
          refine ithe_eq ⟨i + 1, res y n, rfl, by rw [← hloc, hi']⟩ ?_
          rintro r ⟨m', t', ht', hm'⟩
          have := decode_eq_of_len (sim J γ (pad (res y n))) (k := m') (l := i + 1)
            (by rw [hm', ← hloc, hi', Str.len_snoc, Str.len_snoc, ht'])
          rw [hm', ← hloc, hi'] at this
          exact (Str.snoc_inj.1 this).2
        exact ⟨i + 1, by rw [hi', res_succ, hy n hn, hr]⟩
      · -- a block of the opponent
        obtain ⟨k, hk⟩ := exists_opponent_block hn hm
        exact ⟨k, by rw [hk, res_succ, len_res]⟩
  exact side_of_decode hz fun n => (key n).imp fun m hm => by rw [hm]

/-- **Coding natural numbers.** If all alternating games on `2^ω` are determined, then so are all
alternating games on `ω^ω`. -/
theorem integer_games (h : ∀ A : SeqSet V Bool, PureWin true A ∨ PureWin false (compl A))
    (B : SeqSet V (N V)) : PureWin true B ∨ PureWin false (compl B) := by
  rcases h (binaryGame B) with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
  · exact .inl ⟨integerStrategy true γ, fun y hy => integerStrategy_wins (J := true) hγ hy⟩
  · exact .inr ⟨integerStrategy false γ, fun y hy => integerStrategy_wins (J := false) hγ hy⟩

end Blackwell
