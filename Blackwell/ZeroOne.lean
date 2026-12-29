import Blackwell.Alternating

/-!
# The zero–one law of Martin and Vervoort

If an alternating game with winning set `A ⊆ 2^ω` has a value `v`, then `v` is `0` or `1`. See
M. Vervoort's dissertation (Theorem 5.3.3), and D. A. Martin, I. Neeman and M. Vervoort, *The
strength of Blackwell determinacy* (Lemma 3.7). The proof uses inner weights only.

Let `σ, τ` be nearly optimal strategies and let `f(s)` be the inner weight of `A` from the position
`s` under `(σ, τ)`. Two estimates for the mean of `f (1 - f)` at a level `m` are compared.

* `lowV_mul_le`: in the finite game with terminal payoff `f`, the mean of `f (1 - f)` is at least
  the product of what `σ` guarantees for `f` and what `τ` guarantees for `1 - f`. These guarantees
  are near `v` and `1 - v`.
* A single certificate for `A` shows that at high levels `f` is near `1` on a set of weight near
  `v`, while the mean of `f` is near `v`. So the mean of `f (1 - f)` is near `0`.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {α : Type*} [ICode V α]

lemma Internal.isBeh {X : Type*} [ICode V X] {f : α → IFun V (Str V X × Bool) R}
    (hf : Internal V f) : Internal V fun x => IsBeh (f x) := by
  have : (fun x => IsBeh (f x)) = fun x => (∀ h a, 0 ≤ f x (h, a)) ∧
      ∀ h, f x (h, false) + f x (h, true) = 1 :=
    funext fun x => propext ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]; internal

lemma Internal.altKer {J : Bool} {σ ρ : α → IFun V (Str V Bool × Bool) R} (hσ : Internal V σ)
    (hρ : Internal V ρ) : Internal V fun x => altKer J (σ x) (ρ x) := by
  classical
  unfold Blackwell.altKer; internal

attribute [internal] Internal.isBeh Internal.altKer

/-- The players of `altKer` in the other order. -/
lemma altKer_swap (σ τ : IFun V (Str V Bool × Bool) R) : altKer true σ τ = altKer false τ σ := by
  classical
  ext ⟨s, a⟩
  rw [altKer_apply, altKer_apply]
  cases turn s <;> simp

/-! ### The finite game -/

open Classical in
/-- What the player `J` guarantees for the mean of `g` after `k` more moves by using `σ`: the
average over the next move if `J` is to move, and the minimum otherwise. -/
noncomputable def lowV (J : Bool) (σ : IFun V (Str V Bool × Bool) R) (g : IFun V (Str V Bool) R)
    (k : N V) : IFun V (Str V Bool) R :=
  nrec g ⟨fun p => ⟨fun s => if turn s = J then
      σ (s, true) * p.2 (s ⌢ true) + σ (s, false) * p.2 (s ⌢ false)
    else min (p.2 (s ⌢ true)) (p.2 (s ⌢ false)), by internal⟩, by internal⟩ k

lemma Internal.lowV {J : Bool} {σ : IFun V (Str V Bool × Bool) R} {g : IFun V (Str V Bool) R}
    {k : α → N V} (hk : Internal V k) : Internal V fun x => lowV J σ g (k x) := by
  classical
  unfold Blackwell.lowV; internal

attribute [internal] Internal.lowV

variable {J : Bool} {σ τ ρ : IFun V (Str V Bool × Bool) R} {f g : IFun V (Str V Bool) R}

@[simp] lemma lowV_zero : lowV J σ g 0 = g := nrec_zero

open Classical in
lemma lowV_succ (k : N V) (s : Str V Bool) : lowV J σ g (k + 1) s = if turn s = J then
      σ (s, true) * lowV J σ g k (s ⌢ true) + σ (s, false) * lowV J σ g k (s ⌢ false)
    else min (lowV J σ g k (s ⌢ true)) (lowV J σ g k (s ⌢ false)) := by
  unfold lowV; rw [← N.succ_eq, nrec_succ]; rfl

lemma lowV_nonneg (hσ : IsBeh σ) (hg : ∀ s, 0 ≤ g s) (k : N V) (s : Str V Bool) :
    0 ≤ lowV J σ g k s := by
  induction k using N.ind generalizing s with
  | hP => internal
  | zero => rw [lowV_zero]; exact hg s
  | succ k ih =>
    rw [lowV_succ]
    split_ifs
    · exact add_nonneg (mul_nonneg (hσ.nonneg _ _) (ih _)) (mul_nonneg (hσ.nonneg _ _) (ih _))
    · exact le_min (ih _) (ih _)

/-- The guarantee is attained by an opponent, who takes the least bit with the smaller value. -/
lemma exists_lowV (J : Bool) (σ : IFun V (Str V Bool × Bool) R) (g : IFun V (Str V Bool) R)
    (m : N V) : ∃ ρ, IsBeh ρ ∧ Ex (altKer J σ ρ) g m Str.nil = lowV J σ g m Str.nil := by
  classical
  have key : ∀ k : N V, ∃ ρ, IsBeh ρ ∧ ∀ s, s.len + k = m →
      Ex (altKer J σ ρ) g k s = lowV J σ g k s := by
    intro k
    induction k using N.ind with
    | hP => internal
    | zero =>
      exact ⟨pureB R ⟨fun _ => false, by internal⟩, pureB_isBeh _, fun s _ => by simp⟩
    | succ k ih =>
      obtain ⟨ρ, hρ, hρ'⟩ := ih
      -- the least minimizing bit
      let r : Str V Bool → Bool := fun s =>
        if lowV J σ g k (s ⌢ false) ≤ lowV J σ g k (s ⌢ true) then false else true
      have hr : Internal V r := by simp only [r]; internal
      have hr' : ∀ s, lowV J σ g k (s ⌢ r s) =
          min (lowV J σ g k (s ⌢ true)) (lowV J σ g k (s ⌢ false)) := fun s => by
        by_cases h : lowV J σ g k (s ⌢ false) ≤ lowV J σ g k (s ⌢ true)
        · simp only [r, h, ite_true, min_eq_right]
        · simp only [r, h, ite_false]; exact (min_eq_left (not_le.1 h).le).symm
      let ρ' : IFun V (Str V Bool × Bool) R :=
        ⟨fun p => if p.1.len + (k + 1) = m then (if p.2 = r p.1 then 1 else 0) else ρ p,
          by internal⟩
      refine ⟨ρ', ⟨fun s a => ?_, fun s => ?_⟩, fun s hs => ?_⟩
      · simp only [ρ', IFun.coe_mk]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
        · exact hρ.nonneg _ _
      · by_cases h : s.len + (k + 1) = m
        · simp only [ρ', IFun.coe_mk, h, ite_true]; cases r s <;> simp
        · simp only [ρ', IFun.coe_mk, h, ite_false]; exact hρ.sum_one s
      · have h₁ : ∀ a, Ex (altKer J σ ρ') g k (s ⌢ a) = lowV J σ g k (s ⌢ a) := fun a => by
          rw [← hρ' (s ⌢ a) (by rw [Str.len_snoc, add_assoc, add_comm 1 k, hs])]
          refine Ex_congr_ker fun t b ht _ => ?_
          have : t.len + (k + 1) ≠ m := fun h => by
            rw [← hs] at h
            have := add_right_cancel h
            rw [Str.len_snoc, this] at ht
            exact absurd (N.lt_add_one' _) (not_lt.2 ht)
          simp only [altKer_apply, ρ', IFun.coe_mk, this, ite_false]
        rw [Ex_succ, Fintype.sum_bool, h₁, h₁, lowV_succ, altKer_apply, altKer_apply]
        by_cases ht : turn s = J
        · simp only [ht, ite_true]
        · simp only [ht, ite_false]
          rw [← hr' s]
          simp only [ρ', IFun.coe_mk, hs, ite_true]
          cases r s <;> simp
  obtain ⟨ρ, hρ, h⟩ := key m
  exact ⟨ρ, hρ, h _ (by simp)⟩

/-- **The finite estimate.** If I plays `σ` and II plays `τ`, then the mean of `f · g` is at least
the product of the guarantee of `σ` for `f` and the guarantee of `τ` for `g`. -/
theorem lowV_mul_le (hσ : IsBeh σ) (hτ : IsBeh τ) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (k : N V) (s : Str V Bool) : lowV true σ f k s * lowV false τ g k s ≤
      Ex (altKer true σ τ) ⟨fun s => f s * g s, by internal⟩ k s := by
  classical
  induction k using N.ind generalizing s with
  | hP => internal
  | zero => simp
  | succ k ih =>
    rw [Ex_succ, Fintype.sum_bool, lowV_succ, lowV_succ, altKer_apply, altKer_apply]
    have f₁ := lowV_nonneg (J := true) hσ hf k (s ⌢ true)
    have f₀ := lowV_nonneg (J := true) hσ hf k (s ⌢ false)
    have g₁ := lowV_nonneg (J := false) hτ hg k (s ⌢ true)
    have g₀ := lowV_nonneg (J := false) hτ hg k (s ⌢ false)
    have h₁ := ih (s ⌢ true)
    have h₀ := ih (s ⌢ false)
    cases ht : turn s with
    | true =>
      simp only [ite_true, Bool.true_eq_false, ite_false]
      have a₁ := mul_le_mul_of_nonneg_left h₁ (hσ.nonneg s true)
      have a₀ := mul_le_mul_of_nonneg_left h₀ (hσ.nonneg s false)
      have b₁ := mul_le_mul_of_nonneg_left (min_le_left (lowV false τ g k (s ⌢ true))
        (lowV false τ g k (s ⌢ false))) (mul_nonneg (hσ.nonneg s true) f₁)
      have b₀ := mul_le_mul_of_nonneg_left (min_le_right (lowV false τ g k (s ⌢ true))
        (lowV false τ g k (s ⌢ false))) (mul_nonneg (hσ.nonneg s false) f₀)
      linarith
    | false =>
      simp only [ite_true, Bool.false_eq_true, ite_false]
      have a₁ := mul_le_mul_of_nonneg_left h₁ (hτ.nonneg s true)
      have a₀ := mul_le_mul_of_nonneg_left h₀ (hτ.nonneg s false)
      have b₁ := mul_le_mul_of_nonneg_right (min_le_left (lowV true σ f k (s ⌢ true))
        (lowV true σ f k (s ⌢ false))) (mul_nonneg (hτ.nonneg s true) g₁)
      have b₀ := mul_le_mul_of_nonneg_right (min_le_right (lowV true σ f k (s ⌢ true))
        (lowV true σ f k (s ⌢ false))) (mul_nonneg (hτ.nonneg s false) g₀)
      linarith

/-! ### Pasting strategies at a level -/

/-- If `J` plays `σ`, the opponent plays `ρ` for `m` moves and `τ` afterwards, then the mean after
`m` moves of the inner weights under `(σ, τ)` is above every bound that `σ` guarantees. -/
lemma lt_Ex_of_guarantee {A : SeqSet V Bool} {t : R} (hσ : IsBeh σ) (hτ : IsBeh τ) (hρ : IsBeh ρ)
    (h : ∀ ρ, IsBeh ρ → t < iw (altKer J σ ρ) A Str.nil)
    (hf : ∀ s, f s = iw (altKer J σ τ) A s) (m : N V) :
    t < Ex (altKer J σ ρ) f m Str.nil := by
  classical
  let ρ' : IFun V (Str V Bool × Bool) R :=
    ⟨fun p => if p.1.len < m then ρ p else τ p, by internal⟩
  have hρ' : IsBeh ρ' := by
    refine ⟨fun s a => ?_, fun s => ?_⟩
    · simp only [ρ', IFun.coe_mk]; split_ifs; exacts [hρ.nonneg _ _, hτ.nonneg _ _]
    · by_cases hs : s.len < m
      · simp only [ρ', IFun.coe_mk, hs, ite_true]; exact hρ.sum_one s
      · simp only [ρ', IFun.coe_mk, hs, ite_false]; exact hτ.sum_one s
  have hκ := altKer_isKer (J := J) hσ hρ'
  refine (h ρ' hρ').trans_le ((iw_le_Ex (f := ⟨fun s => iw (altKer J σ ρ') A s, by internal⟩) hκ A
    (fun _ => rfl) m Str.nil).trans (le_of_eq ?_))
  have h₁ : Ex (altKer J σ ρ') f m Str.nil = Ex (altKer J σ ρ) f m Str.nil :=
    Ex_congr_ker fun s a _ hs => by
      have : s.len < m := by simpa using hs
      simp only [altKer_apply, ρ', IFun.coe_mk, this, ite_true]
  rw [← h₁]
  refine Ex_congr_of hκ ⟨fun _ => True, by internal⟩ (fun _ _ _ _ => trivial) trivial
    fun s _ hs => ?_
  rw [Str.len_nil, zero_add] at hs
  rw [IFun.coe_mk, hf]
  refine iw_congr fun t a ht => ?_
  have : ¬ t.len < m := not_lt.2 (hs ▸ ht)
  simp only [altKer_apply, ρ', IFun.coe_mk, this, ite_false]

/-- The mean of the limit function of a tree is the same at all levels. -/
lemma Ex_lim {κ : IFun V (Str V Bool × Bool) R} (hκ : IsKer κ) {T : IFun V (Str V Bool) Prop}
    (hT : IsTree T) (m : N V) (s : Str V Bool) : Ex κ (lim κ T) m s = lim κ T s := by
  induction m using N.ind generalizing s with
  | hP => internal
  | zero => simp
  | succ m ih => rw [Ex_succ, lim_eq_sum hκ hT s]; simp only [ih]

/-- **Zero–one law.** The value of an alternating game is `0` or `1`. (That a value lies between `0`
and `1` is clear and not needed.) -/
theorem zero_one {A : SeqSet V Bool} {v : R} (hv : AltValue A v) : v ≤ 0 ∨ 1 ≤ v := by
  by_contra hn
  push Not at hn
  obtain ⟨hv₀, hv₁⟩ := hn
  have hq : 0 < v * (1 - v) := mul_pos hv₀ (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = v * (1 - v) / 8 := ⟨_, rfl⟩
  have hε₀ : 0 < ε := by rw [hε]; positivity
  have hεv : ε < v := by rw [hε]; nlinarith
  have hεv' : ε < 1 - v := by rw [hε]; nlinarith
  obtain ⟨⟨σ, hσ, hσ'⟩, τ, hτ, hτ'⟩ := hv ε hε₀
  have hκ := altKer_isKer (J := true) hσ hτ
  let f : IFun V (Str V Bool) R := ⟨fun s => iw (altKer true σ τ) A s, by internal⟩
  have f₀ : ∀ s, 0 ≤ f s := fun s => iw_nonneg _ _ _
  have f₁ : ∀ s, f s ≤ 1 := fun s => iw_le_one _ _ _
  let g : IFun V (Str V Bool) R := ⟨fun s => 1 - f s, by internal⟩
  let g' : IFun V (Str V Bool) R := ⟨fun s => iw (altKer false τ σ) (compl A) s, by internal⟩
  have hg : ∀ s, g' s ≤ g s := fun s => by
    have := iw_add_le_one hκ (A := A) (B := compl A) s fun z hz => hz.2 hz.1
    simp only [g, g', IFun.coe_mk, f, ← altKer_swap]; linarith
  -- one certificate for `A`, and the tree of its positive values
  obtain ⟨c, hc, hc'⟩ := exists_cert (hσ' τ hτ)
  have hT := posTree_isTree c
  have hlim : v - ε < lim (altKer true σ τ) (posTree c) Str.nil :=
    hc'.trans_le ((lim_spec hκ _ _).2 _ (hc.le_Ex_posTree hκ))
  have hlf : ∀ s, lim (altKer true σ τ) (posTree c) s ≤ f s := fun s =>
    (lim_isCert hκ hT s fun z _ hz => hc.good z (by simp) fun m _ => by
      rcases le_total s.len m with h | h
      · exact posTree_pos (hz m h)
      · exact posTree_pos (posTree_of_le (hz s.len le_rfl) h)).le_iw
  obtain ⟨m, hm⟩ := exists_Ex_lt_lim hκ (posTree c) Str.nil hε₀
  -- the first estimate
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_lowV true σ f m
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_lowV false τ g m
  have h₃ : v - ε < lowV true σ f m Str.nil := by
    rw [← h₁]; exact lt_Ex_of_guarantee hσ hτ hρ₁ hσ' (fun _ => rfl) m
  have h₄ : 1 - v - ε < lowV false τ g m Str.nil := by
    rw [← h₂]
    exact (lt_Ex_of_guarantee (f := g') hτ hσ hρ₂ hτ' (fun _ => rfl) m).trans_le
      (Ex_mono (altKer_isKer hτ hρ₂) hg m _)
  have h₅ := lowV_mul_le hσ hτ f₀ (g := g) (fun s => by simp only [g, IFun.coe_mk]; linarith [f₁ s])
    m Str.nil
  have h₆ : (v - ε) * (1 - v - ε) ≤ lowV true σ f m Str.nil * lowV false τ g m Str.nil :=
    mul_le_mul h₃.le h₄.le (by linarith) (by linarith)
  -- the mean of `f` is at most `v + ε`
  have h₇ : Ex (altKer true σ τ) f m Str.nil < v + ε := by
    have h := lt_Ex_of_guarantee (f := g') hτ hσ hσ hτ' (fun _ => rfl) m
    have h' := Ex_mono (altKer_isKer (J := false) hτ hσ) hg m Str.nil
    rw [← altKer_swap] at h h'
    have h'' : Ex (altKer true σ τ) g m Str.nil = 1 - Ex (altKer true σ τ) f m Str.nil := by
      rw [Ex_sub (G := g) (g := ⟨fun _ => 1, .const _⟩) (g' := f) (fun _ => rfl),
        Ex_const (g := ⟨fun _ => 1, .const _⟩) hκ (b := 1) (fun _ => rfl)]
    linarith
  -- the second estimate
  let D : IFun V (Str V Bool) R :=
    ⟨fun s => ind R (posTree c) s - lim (altKer true σ τ) (posTree c) s, by internal⟩
  let F : IFun V (Str V Bool) R :=
    ⟨fun s => f s - lim (altKer true σ τ) (posTree c) s, by internal⟩
  let W : IFun V (Str V Bool) R := ⟨fun s => D s + F s, by internal⟩
  have h₈ : Ex (altKer true σ τ) ⟨fun s => f s * g s, by internal⟩ m Str.nil ≤
      Ex (altKer true σ τ) W m Str.nil := by
    refine Ex_mono hκ (fun s => ?_) m _
    have a₁ := hlf s
    have a₂ := lim_le_ind hκ (posTree c) s
    have a₃ := lim_nonneg hκ (posTree c) s
    simp only [W, D, F, IFun.coe_mk, g]
    by_cases hs : posTree c s
    · rw [ind_pos hs]; nlinarith [f₀ s, f₁ s]
    · rw [ind_neg hs] at a₂ ⊢; nlinarith [f₀ s, f₁ s]
  rw [Ex_linear (G := W) (g := D) (g' := F) 1 1 (fun s => by simp only [W, IFun.coe_mk]; ring),
    Ex_sub (G := D) (g := ind R (posTree c)) (g' := lim (altKer true σ τ) (posTree c))
      (fun _ => rfl),
    Ex_sub (G := F) (g := f) (g' := lim (altKer true σ τ) (posTree c)) (fun _ => rfl),
    Ex_lim hκ hT] at h₈
  have h₉ : (v - ε) * (1 - v - ε) = 8 * ε - ε + ε ^ 2 := by rw [hε]; ring
  nlinarith [sq_nonneg ε]

/-- By binary Blackwell determinacy, in each alternating binary game one of the players has a
behavioral strategy with inner winning weight above `15/16` against every opponent. -/
theorem exists_strong (hI : Interface V R) (A : SeqSet V Bool) :
    Strong R true A ∨ Strong R false (compl A) := by
  obtain ⟨v, hv⟩ := exists_value hI A
  obtain ⟨⟨σ, hσ, hσ'⟩, τ, hτ, hτ'⟩ := hv (1 / 16) (by norm_num)
  rcases zero_one hv with h | h
  · exact .inr ⟨τ, hτ, fun ρ hρ => lt_of_le_of_lt (by linarith) (hτ' ρ hρ)⟩
  · exact .inl ⟨σ, hσ, fun ρ hρ => lt_of_le_of_lt (by linarith) (hσ' ρ hρ)⟩

end Blackwell
