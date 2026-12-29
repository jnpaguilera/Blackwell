import Blackwell.Integers

/-!
# Equality of the values of alternating games

Binary Blackwell determinacy concerns simultaneous moves. An alternating game with winning set
`A ⊆ 2^ω` is simulated as follows. In even rounds the bit of player I is *active* and the bit of
player II *inactive*, in odd rounds conversely. A player whose inactive bit is `1` loses, and the
first such bit decides. If there is none, the active bits form a sequence, and I wins if it is in
`A`. A strategy `α` of the player `J` in this game is used in the alternating game on the histories
without inactive ones, and it is at least as good there (`iw_simulation`). Applied to both players
this gives a value of the alternating game (`exists_value`).
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {α : Type*} [ICode V α]

/-! ### The simultaneous game -/

/-- The bit of player `J` in a pair of bits. -/
def bitOf (J : Bool) (p : Bool × Bool) : Bool := cond J p.1 p.2

/-- The pair in which the player `t` writes `a` and the other player writes `b`. -/
def mkPair (t a b : Bool) : Bool × Bool := cond t (a, b) (b, a)

lemma Internal.bitOf {f : α → Bool} {g : α → Bool × Bool} (hf : Internal V f)
    (hg : Internal V g) : Internal V fun x => bitOf (f x) (g x) := by
  unfold Blackwell.bitOf; internal

lemma Internal.mkPair {f g h : α → Bool} (hf : Internal V f) (hg : Internal V g)
    (hh : Internal V h) : Internal V fun x => mkPair (f x) (g x) (h x) := by
  unfold Blackwell.mkPair; internal

attribute [internal] Internal.bitOf Internal.mkPair

@[simp] lemma bitOf_mkPair (t a b : Bool) : bitOf t (mkPair t a b) = a := by cases t <;> rfl
@[simp] lemma bitOf_not_mkPair (t a b : Bool) : bitOf (!t) (mkPair t a b) = b := by cases t <;> rfl
lemma mkPair_bitOf (t : Bool) (p : Bool × Bool) : mkPair t (bitOf t p) (bitOf (!t) p) = p := by
  cases t <;> rfl

/-- In round `n` the inactive bit is `0`. -/
def Legal (z : Seq V (Bool × Bool)) (n : N V) : Prop := bitOf (!turn (res z n)) (z n) = false

lemma Internal.legal {z : α → Seq V (Bool × Bool)} {n : α → N V} (hz : Internal V z)
    (hn : Internal V n) : Internal V fun x => Legal (z x) (n x) := by unfold Legal; internal

attribute [internal] Internal.legal

/-- The sequence of the active bits. -/
noncomputable def active (z : Seq V (Bool × Bool)) : Seq V Bool :=
  ⟨fun n => bitOf (turn (res z n)) (z n), by internal⟩

lemma Internal.active {z : α → Seq V (Bool × Bool)} (hz : Internal V z) :
    Internal V fun x => active (z x) := by unfold Blackwell.active; internal

attribute [internal] Internal.active

/-- The winning set of player I: the first inactive `1` is written by II, or all inactive bits are
`0` and the active bits form an element of `A`. -/
def simultaneous (A : SeqSet V Bool) : SeqSet V (Bool × Bool) :=
  ⟨fun z => (∃ n, (∀ k < n, Legal z k) ∧ ¬ Legal z n ∧ turn (res z n) = true) ∨
    ((∀ n, Legal z n) ∧ A (active z)), by internal⟩

lemma first_unique {z : Seq V (Bool × Bool)} {m n : N V} (hm : ∀ k < m, Legal z k)
    (hm' : ¬ Legal z m) (hn : ∀ k < n, Legal z k) (hn' : ¬ Legal z n) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd (hn m h) hm'
  · exact h
  · exact absurd (hm n h) hn'

/-- If `J` wins, the first inactive `1` is not written by `J`. -/
lemma turn_of_side {J : Bool} {A : SeqSet V Bool} {z : Seq V (Bool × Bool)}
    (hz : side J (simultaneous A) z) {n : N V} (hn : ∀ k < n, Legal z k) (hn' : ¬ Legal z n) :
    turn (res z n) = J := by
  cases J with
  | true =>
    rcases (show simultaneous A z from hz) with ⟨m, hm, hm', ht⟩ | ⟨h, -⟩
    · rw [first_unique hn hn' hm hm']; exact ht
    · exact absurd (h n) hn'
  | false =>
    rw [← Bool.not_eq_true]
    exact fun ht => (show ¬ simultaneous A z from hz) (.inl ⟨n, hn, hn', ht⟩)

/-- If `J` wins without inactive ones, then the active bits are a win for `J`. -/
lemma side_active {J : Bool} {A : SeqSet V Bool} {z : Seq V (Bool × Bool)}
    (hz : side J (simultaneous A) z) (hl : ∀ n, Legal z n) : side J A (active z) := by
  cases J with
  | true =>
    rcases (show simultaneous A z from hz) with ⟨m, -, hm, -⟩ | ⟨-, h⟩
    · exact absurd (hl m) hm
    · exact h
  | false => exact fun h => (show ¬ simultaneous A z from hz) (.inr ⟨hl, h⟩)

/-! ### Histories without inactive ones -/

/-- The history with active bits `s` and inactive bits `0`. -/
noncomputable def embed (s : Str V Bool) : Str V (Bool × Bool) :=
  srec Str.nil ⟨fun p => p.2 ⌢ mkPair (turn p.1.1) p.1.2 false, by internal⟩ s

/-- The active bits of a history. -/
noncomputable def activeStr (h : Str V (Bool × Bool)) : Str V Bool :=
  srec Str.nil ⟨fun p => p.2 ⌢ bitOf (turn p.1.1) p.1.2, by internal⟩ h

lemma Internal.embed {f : α → Str V Bool} (hf : Internal V f) :
    Internal V fun x => embed (f x) := by unfold Blackwell.embed; internal

lemma Internal.activeStr {f : α → Str V (Bool × Bool)} (hf : Internal V f) :
    Internal V fun x => activeStr (f x) := by unfold Blackwell.activeStr; internal

attribute [internal] Internal.embed Internal.activeStr

@[simp] lemma embed_nil : embed (Str.nil : Str V Bool) = Str.nil := srec_nil

lemma embed_snoc (s : Str V Bool) (a : Bool) :
    embed (s ⌢ a) = embed s ⌢ mkPair (turn s) a false := srec_snoc s a

@[simp] lemma len_embed (s : Str V Bool) : (embed s).len = s.len := by
  induction s using Str.ind with
  | hP => internal
  | nil => simp
  | snoc s a ih => rw [embed_snoc, Str.len_snoc, Str.len_snoc, ih]

@[simp] lemma turn_embed (s : Str V Bool) : turn (embed s) = turn s :=
  turn_eq_of_len (len_embed s)

@[simp] lemma activeStr_embed (s : Str V Bool) : activeStr (embed s) = s := by
  induction s using Str.ind with
  | hP => internal
  | nil => simp [activeStr]
  | snoc s a ih =>
    have : activeStr (embed s ⌢ mkPair (turn s) a false) =
        activeStr (embed s) ⌢ bitOf (turn (embed s)) (mkPair (turn s) a false) := srec_snoc _ _
    rw [embed_snoc, this, ih, turn_embed, bitOf_mkPair]

lemma legal_of_embed {z : Seq V (Bool × Bool)} {s : Str V Bool} (h : res z s.len = embed s) :
    ∀ k < s.len, Legal z k := by
  induction s using Str.ind with
  | hP => internal
  | nil => exact fun k hk => absurd hk (by rw [Str.len_nil]; exact not_lt.2 zero_le)
  | snoc s a ih =>
    rw [Str.len_snoc, res_succ, embed_snoc, Str.snoc_inj] at h
    intro k hk
    rw [Str.len_snoc] at hk
    rcases (N.lt_add_one_iff'.1 hk).lt_or_eq with hk | rfl
    · exact ih h.1 k hk
    · unfold Legal; rw [h.1, h.2, turn_embed, bitOf_not_mkPair]

/-! ### Comparison of the inner weights -/

/-- Simultaneous play, where `α` is the strategy of `J` and `β` that of the other player. -/
noncomputable def simKer (J : Bool) (α β : IFun V (Str V (Bool × Bool) × Bool) R) :
    IFun V (Str V (Bool × Bool) × (Bool × Bool)) R := cond J (pairKer α β) (pairKer β α)

lemma simKer_apply (J : Bool) (α β : IFun V (Str V (Bool × Bool) × Bool) R)
    (h : Str V (Bool × Bool)) (p : Bool × Bool) :
    simKer J α β (h, p) = α (h, bitOf J p) * β (h, bitOf (!J) p) := by
  cases J
  · simp only [simKer, Bool.cond_false, pairKer_apply, bitOf, Bool.not_false, Bool.cond_true]
    exact mul_comm _ _
  · rfl

lemma simKer_isKer (J : Bool) {α β : IFun V (Str V (Bool × Bool) × Bool) R} (hα : IsBeh α)
    (hβ : IsBeh β) : IsKer (simKer J α β) := by
  cases J
  · exact pairKer_isKer hβ hα
  · exact pairKer_isKer hα hβ

/-- A sum over pairs of bits, arranged by the bits of `J` and of the other player. -/
lemma sum_pairs (J : Bool) (f : Bool × Bool → R) : ∑ p, f p =
    (f (mkPair J false false) + f (mkPair J true false)) +
      (f (mkPair J false true) + f (mkPair J true true)) := by
  cases J <;> 
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, mkPair, Bool.cond_true,
      Bool.cond_false] <;>
    ring

open Classical in
/-- The simultaneous strategy of the opponent of `J` that writes `0` when inactive and plays `ρ` on
the active bits when active. -/
noncomputable def liftOpp (J : Bool) (ρ : IFun V (Str V Bool × Bool) R) :
    IFun V (Str V (Bool × Bool) × Bool) R :=
  ⟨fun p => if turn p.1 = J then (if p.2 = false then 1 else 0) else ρ (activeStr p.1, p.2),
    by internal⟩

lemma liftOpp_isBeh (J : Bool) {ρ : IFun V (Str V Bool × Bool) R} (hρ : IsBeh ρ) :
    IsBeh (liftOpp J ρ) where
  nonneg h a := by
    simp only [liftOpp, IFun.coe_mk]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact hρ.nonneg _ _
  sum_one h := by
    by_cases h₁ : turn h = J
    · simp [liftOpp, h₁]
    · simp only [liftOpp, IFun.coe_mk, h₁, ite_false]
      exact hρ.sum_one _

lemma posTree_of_le {X : Type*} [ICode V X] [Fintype X] {c : IFun V (Str V X) R}
    {z : Seq V X} {m n : N V}
    (hn : posTree c (res z n)) (hmn : m ≤ n) : posTree c (res z m) := by
  obtain ⟨d, rfl⟩ := hmn
  induction d using N.ind with
  | hP => internal
  | zero => simpa using hn
  | succ d ih =>
    rw [← add_assoc, res_succ] at hn
    exact ih (posTree_isTree c _ _ hn)

/-- **The simulation.** For a strategy `α` of `J` in the simultaneous game, the alternating strategy
`σ(s) = α(e(s))` is at least as good against each opponent `ρ`. -/
theorem iw_simulation (J : Bool) (A : SeqSet V Bool)
    {α : IFun V (Str V (Bool × Bool) × Bool) R} (hα : IsBeh α)
    {ρ : IFun V (Str V Bool × Bool) R} (hρ : IsBeh ρ) :
    iw (simKer J α (liftOpp J ρ)) (side J (simultaneous A)) Str.nil ≤
      iw (altKer J ⟨fun p => α (embed p.1, p.2), by internal⟩ ρ) (side J A) Str.nil := by
  classical
  have hκ := simKer_isKer J hα (liftOpp_isBeh J hρ)
  refine iw_le fun c hc => ?_
  rcases (hc.nonneg Str.nil).eq_or_lt with h0 | h0
  · rw [← h0]; exact iw_nonneg _ _ _
  let d : IFun V (Str V Bool) R :=
    ⟨fun s => if posTree c (embed s) then c (embed s) else 0, by internal⟩
  have d_pos : ∀ s, posTree c (embed s) → d s = c (embed s) := fun s hs => by simp [d, hs]
  have d_neg : ∀ s, ¬ posTree c (embed s) → d s = 0 := fun s hs => by simp [d, hs]
  have d_nonneg : ∀ s, 0 ≤ d s := fun s => by
    by_cases hs : posTree c (embed s)
    · rw [d_pos s hs]; exact hc.nonneg _
    · rw [d_neg s hs]
  have d_snoc : ∀ s a, posTree c (embed s) →
      d (s ⌢ a) = c (embed s ⌢ mkPair (turn s) a false) := fun s a hs => by
    rcases (hc.nonneg (embed s ⌢ mkPair (turn s) a false)).eq_or_lt with h | h
    · rw [← h]
      refine d_neg _ fun h' => ?_
      rw [embed_snoc] at h'
      exact absurd (posTree_pos h') (h ▸ lt_irrefl _)
    · rw [← embed_snoc]
      refine d_pos _ ?_
      rw [embed_snoc, posTree_snoc]; exact ⟨hs, h⟩
  -- an inactive `1` of `J` has the value zero
  have illegal : ∀ s, posTree c (embed s) → turn s ≠ J → ∀ p, bitOf (!turn s) p = true →
      c (embed s ⌢ p) = 0 := fun s hs ht p hp => by
    by_contra hn
    have hn' : 0 < c (embed s ⌢ p) := lt_of_le_of_ne (hc.nonneg _) (Ne.symm hn)
    obtain ⟨z, hz, hz'⟩ := exists_branch hκ (fun t _ => hc.sub t (by simp)) hn'
    rw [Str.len_snoc, len_embed, res_succ, Str.snoc_inj] at hz
    have hwin : side J (simultaneous A) z := hc.good z (by simp) fun m _ => by
      rcases le_or_gt m s.len with hm | hm
      · refine posTree_pos (posTree_of_le (n := s.len) ?_ hm)
        rw [hz.1]; exact hs
      · refine (hz' m ?_).1
        rw [Str.len_snoc, len_embed]; exact N.lt_iff_add_one_le.1 hm
    refine ht ?_
    rw [← turn_embed s, ← hz.1]
    refine turn_of_side hwin (legal_of_embed hz.1) ?_
    unfold Legal
    rw [hz.1, hz.2, turn_embed, hp]; simp
  have hd : IsCert (altKer J ⟨fun p => α (embed p.1, p.2), by internal⟩ ρ) (side J A) Str.nil d :=
    by
    refine ⟨d_nonneg, fun s => ?_, fun s _ => ?_, fun x _ hx => ?_⟩
    · by_cases hs : posTree c (embed s)
      · rw [d_pos s hs]; exact hc.le_one _
      · rw [d_neg s hs]; exact zero_le_one
    · by_cases hs : posTree c (embed s)
      · rw [d_pos s hs]
        refine (hc.sub _ (by simp)).trans ?_
        rw [sum_pairs (turn s), Fintype.sum_bool, d_snoc s true hs, d_snoc s false hs]
        simp only [altKer_apply, simKer_apply, IFun.coe_mk]
        by_cases ht : turn s = J
        · -- `J` is active, the opponent writes `0`
          have h₁ : ∀ b, liftOpp J ρ (embed s, b) = if b = false then 1 else 0 := fun b => by
            simp [liftOpp, ht]
          simp only [h₁, ht, ite_true]
          subst ht
          simp only [bitOf_mkPair, bitOf_not_mkPair]
          simp [add_comm]
        · -- `J` is inactive, the opponent plays `ρ`
          have hJ : J = !turn s := by cases J <;> cases h : turn s <;> simp_all
          have h₁ : ∀ a b, liftOpp J ρ (embed s, bitOf (!J) (mkPair (turn s) a b)) = ρ (s, a) :=
            fun a b => by
              have : bitOf (!J) (mkPair (turn s) a b) = a := by rw [hJ, Bool.not_not, bitOf_mkPair]
              simp [liftOpp, ht, this]
          have h₂ : ∀ a, c (embed s ⌢ mkPair (turn s) a true) = 0 := fun a =>
            illegal s hs ht _ (by simp)
          have h₃ : ∀ a b, bitOf J (mkPair (turn s) a b) = b := fun a b => by
            rw [hJ, bitOf_not_mkPair]
          simp only [h₁, h₂, h₃, ht, ite_false, mul_zero, add_zero]
          have h₄ : ∀ a, α (embed s, false) * ρ (s, a) * c (embed s ⌢ mkPair (turn s) a false) ≤
              ρ (s, a) * c (embed s ⌢ mkPair (turn s) a false) := fun a =>
            mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (hρ.nonneg _ _) (hα.le_one _ _)) (hc.nonneg _)
          linarith [h₄ true, h₄ false]
      · rw [d_neg s hs]
        exact Finset.sum_nonneg fun a _ => mul_nonneg ((altKer_isKer (J := J)
          (σ := ⟨fun p => α (embed p.1, p.2), by internal⟩)
          ⟨fun _ _ => hα.nonneg _ _, fun _ => hα.sum_one _⟩ hρ).nonneg _ _) (d_nonneg _)
    · -- a play along which `d` is positive
      have hx' : ∀ m, posTree c (embed (res x m)) := fun m => by
        by_contra hn
        have := hx m (by simp)
        rw [d_neg _ hn] at this; exact lt_irrefl _ this
      let z : Seq V (Bool × Bool) := ⟨fun n => mkPair (turn (res x n)) (x n) false, by internal⟩
      have hz : ∀ m, res z m = embed (res x m) := fun m => by
        induction m using N.ind with
        | hP => internal
        | zero => simp
        | succ m ih => rw [res_succ, res_succ, embed_snoc, ih]; rfl
      have hwin : side J (simultaneous A) z := hc.good z (by simp) fun m _ => by
        rw [hz]; exact posTree_pos (hx' m)
      have hl : ∀ n, Legal z n := fun n => by
        unfold Legal
        rw [hz, turn_embed]; exact bitOf_not_mkPair _ _ _
      have : active z = x := IFun.ext fun n => by
        change bitOf (turn (res z n)) (mkPair (turn (res x n)) (x n) false) = x n
        rw [hz, turn_embed, bitOf_mkPair]
      rw [← this]; exact side_active hwin hl
  have h₀ : d Str.nil = c Str.nil := by
    rw [d_pos _ (by rw [embed_nil]; exact posTree_nil.2 h0), embed_nil]
  rw [← h₀]; exact hd.le_iw

/-- The number `v` is the value of the alternating game won by I on `A`: for each `ε > 0` player I
has a strategy with inner weight of `A` above `v - ε` against every opponent, and II has one with
inner weight of the complement above `1 - v - ε`. -/
def AltValue (A : SeqSet V Bool) (v : R) : Prop := ∀ ε > 0,
  (∃ σ, IsBeh σ ∧ ∀ ρ, IsBeh ρ → v - ε < iw (altKer true σ ρ) A Str.nil) ∧
  (∃ τ, IsBeh τ ∧ ∀ ρ, IsBeh ρ → 1 - v - ε < iw (altKer false τ ρ) (compl A) Str.nil)

/-- By binary Blackwell determinacy every alternating binary game has a value. -/
theorem exists_value (hI : Interface V R) (A : SeqSet V Bool) : ∃ v : R, AltValue A v := by
  obtain ⟨v, hv⟩ := hI (simultaneous A)
  refine ⟨v, fun ε hε => ?_⟩
  obtain ⟨⟨α, hα, hα'⟩, β, hβ, hβ'⟩ := hv ε hε
  exact ⟨⟨_, ⟨fun _ _ => hα.nonneg _ _, fun _ => hα.sum_one _⟩, fun ρ hρ =>
      (hα' _ (liftOpp_isBeh true hρ)).trans_le (iw_simulation true A hα hρ)⟩,
    ⟨_, ⟨fun _ _ => hβ.nonneg _ _, fun _ => hβ.sum_one _⟩, fun ρ hρ =>
      (hβ' _ (liftOpp_isBeh false hρ)).trans_le (iw_simulation false A hβ hρ)⟩⟩

end Blackwell
