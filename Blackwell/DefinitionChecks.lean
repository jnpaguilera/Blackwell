import Blackwell.MainTheorem

/-!
# Checks of the definitions

The theorems in this file are not used in the proof of the main theorem. They show, in an
arbitrary model `M` of ZF and for every complete ordered field `K` of `M`, that the definitions of
`Blackwell.BlackwellGames` behave as intended.

* Weight functions, inner and outer weights, and the lower and upper value of every game exist and
  are unique, and the lower value is at most the upper value. So `BlackwellIn K` says that two
  well-defined numbers agree, and it does not fail for lack of a value.
* If a player has a pure strategy that wins every play, the game has the value `1` or `0`
  (`value_one`, `value_zero`). The examples test which player is which, who sees what, and that the
  current bit of the other player is not visible. Here `aₙ` is the bit of I in round `n` and `bₙ`
  that of II:

  | winning set of I | value |
  |---|---|
  | all plays | `1` |
  | no play | `0` |
  | `a₀ = 1` | `1` |
  | `b₀ = 1` | `0` |
  | `a₁ = b₀` | `1` |
  | `a₀ = b₁` | `0` |
  | `a₀ = b₀` | `1/2` |

  The last example is also stated with the predicates `IsLowerValue` and `IsUpperValue` themselves
  (`official_half`). For the others see `isLowerValue_iff` and `isUpperValue_iff`.
* In an alternating game at most one of the players has a winning strategy (`determined_exclusive`),
  so `Determined` does not hold for lack of plays that follow a strategy.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Blackwell.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Existence and uniqueness -/

section official
variable {K : FieldData M} {Z E : M}

/-- For behavioral strategies there is exactly one weight function. -/
theorem existsUnique_pairWeight (hK : IsRealField K) (hZ : IsMoves Z) {α β : M}
    (hα : IsBehavioral K Z α) (hβ : IsBehavioral K Z β) : ∃! w, IsPairWeight K Z α β w := by
  obtain ⟨_, _, _, hR, _⟩ := exists_represents hK
  obtain rfl := isMoves_iff.1 hZ
  obtain ⟨α, -, rfl⟩ := (isBehavioral_iff hR).1 hα
  obtain ⟨β, -, rfl⟩ := (isBehavioral_iff hR).1 hβ
  exact ⟨_, (isPairWeight_iff hR).2 rfl, fun w hw => (isPairWeight_iff hR).1 hw⟩

/-- For behavioral strategies and any set of plays there is exactly one inner weight. -/
theorem existsUnique_innerProb (hK : IsRealField K) (hZ : IsMoves Z)
    (hE : ∀ p, p ε E → IsPlay p Z) {α β : M} (hα : IsBehavioral K Z α)
    (hβ : IsBehavioral K Z β) : ∃! r, IsInnerProb K Z α β E r := by
  obtain ⟨_, _, _, hR, _⟩ := exists_represents hK
  obtain rfl := isMoves_iff.1 hZ
  obtain ⟨α, hα', rfl⟩ := (isBehavioral_iff hR).1 hα
  obtain ⟨β, hβ', rfl⟩ := (isBehavioral_iff hR).1 hβ
  have h := fun r => isInnerProb_iff hR (exists_codes hE) hα' hβ' (r := r)
  exact ⟨_, (h _).2 rfl, fun r hr => (h r).1 hr⟩

/-- For behavioral strategies and any set of plays there is exactly one outer weight. -/
theorem existsUnique_outerProb (hK : IsRealField K) (hZ : IsMoves Z)
    (hE : ∀ p, p ε E → IsPlay p Z) {α β : M} (hα : IsBehavioral K Z α)
    (hβ : IsBehavioral K Z β) : ∃! r, IsOuterProb K Z α β E r := by
  obtain ⟨_, _, _, hR, _⟩ := exists_represents hK
  obtain rfl := isMoves_iff.1 hZ
  obtain ⟨α, hα', rfl⟩ := (isBehavioral_iff hR).1 hα
  obtain ⟨β, hβ', rfl⟩ := (isBehavioral_iff hR).1 hβ
  have h := fun r => isOuterProb_iff hR (exists_codes hE) hα' hβ' (r := r)
  exact ⟨_, (h _).2 rfl, fun r hr => (h r).1 hr⟩

/-- Every game has exactly one lower value. -/
theorem existsUnique_lowerValue (hK : IsRealField K) (hZ : IsMoves Z)
    (hE : ∀ p, p ε E → IsPlay p Z) : ∃! v, IsLowerValue K Z E v := by
  obtain ⟨_, _, _, hR, _⟩ := exists_represents hK
  obtain rfl := isMoves_iff.1 hZ
  have h := fun v => isLowerValue_iff hR (exists_codes hE) (v := v)
  exact ⟨_, (h _).2 rfl, fun v hv => (h v).1 hv⟩

/-- Every game has exactly one upper value. -/
theorem existsUnique_upperValue (hK : IsRealField K) (hZ : IsMoves Z)
    (hE : ∀ p, p ε E → IsPlay p Z) : ∃! v, IsUpperValue K Z E v := by
  obtain ⟨_, _, _, hR, _⟩ := exists_represents hK
  obtain rfl := isMoves_iff.1 hZ
  have h := fun v => isUpperValue_iff hR (exists_codes hE) (v := v)
  exact ⟨_, (h _).2 rfl, fun v hv => (h v).1 hv⟩

/-- The lower value is at most the upper value. -/
theorem lowerValue_le_upperValue (hK : IsRealField K) (hZ : IsMoves Z)
    (hE : ∀ p, p ε E → IsPlay p Z) {v v' : M} (hv : IsLowerValue K Z E v)
    (hv' : IsUpperValue K Z E v') : App K.le v v' := by
  obtain ⟨_, _, _, hR, _⟩ := exists_represents hK
  obtain rfl := isMoves_iff.1 hZ
  rw [(isLowerValue_iff hR (exists_codes hE)).1 hv, (isUpperValue_iff hR (exists_codes hE)).1 hv']
  exact (hR.le _ _).2 (lowerV_le_upperV _)

end official

/-! ### Values of simple games -/

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode M R] [IReal M R]

/-- A bound that both players can guarantee is the value. -/
lemma value_of_guarantees {E : SeqSet M (Bool × Bool)} {t : R}
    {α β : IFun M (Str M (Bool × Bool) × Bool) R} (hα : IsBeh α) (hβ : IsBeh β)
    (h₁ : ∀ β, IsBeh β → t ≤ iw (pairKer α β) E Str.nil)
    (h₂ : ∀ α, IsBeh α → 1 - t ≤ iw (pairKer α β) (compl E) Str.nil) :
    lowerV R E = t ∧ upperV R E = t := by
  have a₁ : t ≤ lowerV R E := le_trans ((guaranteeI_spec E α).2 (by
    rintro _ ⟨β, hβ, rfl⟩; exact h₁ β hβ)) ((lowerV_spec E).1 ⟨α, hα, rfl⟩)
  have a₂ : upperV R E ≤ t := le_trans ((upperV_spec E).1 ⟨β, hβ, rfl⟩)
    ((guaranteeII_spec E β).2 (by rintro _ ⟨α, hα, rfl⟩; linarith [h₂ α hα]))
  have a₃ := lowerV_le_upperV (R := R) E
  exact ⟨le_antisymm (a₃.trans a₂) a₁, le_antisymm a₂ (a₁.trans a₃)⟩

/-- If all plays of nonzero probability lie in `A`, the inner weight of `A` is `1`. -/
lemma one_le_iw {κ : IFun M (Str M (Bool × Bool) × (Bool × Bool)) R} (hκ : IsKer κ)
    {A : SeqSet M (Bool × Bool)} (hA : ∀ z, (∀ m, κ (res z m, z m) ≠ 0) → A z) :
    1 ≤ iw κ A Str.nil := by
  refine le_iw_of_tree hκ (T := ⟨fun _ => True, by internal⟩) (fun _ _ _ => trivial)
    (fun z _ hz => hA z hz) fun k => ?_
  rw [Ex_const hκ (b := 1) fun s => ind_pos (T := ⟨fun _ => True, _⟩) trivial]

/-- If I has a pure strategy that wins every play, the value is `1`. -/
theorem value_one {E : SeqSet M (Bool × Bool)} (r : IFun M (Str M (Bool × Bool)) Bool)
    (hr : ∀ z : Seq M (Bool × Bool), (∀ n, (z n).1 = r (res z n)) → E z) :
    lowerV R E = 1 ∧ upperV R E = 1 := by
  obtain ⟨β, hβ⟩ := exists_isBeh (M := M) (R := R)
  refine value_of_guarantees (pureB_isBeh r) hβ (fun β hβ => ?_) fun α _ => ?_
  · refine one_le_iw (pairKer_isKer (pureB_isBeh r) hβ) fun z hz => hr z fun n => ?_
    exact eq_of_pureB_ne_zero fun h => hz n (by rw [pairKer_apply, h, zero_mul])
  · rw [sub_self]; exact iw_nonneg _ _ _

/-- If II has a pure strategy that wins every play, the value is `0`. -/
theorem value_zero {E : SeqSet M (Bool × Bool)} (r : IFun M (Str M (Bool × Bool)) Bool)
    (hr : ∀ z : Seq M (Bool × Bool), (∀ n, (z n).2 = r (res z n)) → ¬ E z) :
    lowerV R E = 0 ∧ upperV R E = 0 := by
  obtain ⟨α, hα⟩ := exists_isBeh (M := M) (R := R)
  refine value_of_guarantees hα (pureB_isBeh r) (fun β _ => iw_nonneg _ _ _) fun α hα => ?_
  rw [sub_zero]
  refine one_le_iw (pairKer_isKer hα (pureB_isBeh r)) fun z hz => hr z fun n => ?_
  exact eq_of_pureB_ne_zero fun h => hz n (by rw [pairKer_apply, h, mul_zero])

/-- All plays: value `1`. -/
example : lowerV R (⟨fun _ => True, by internal⟩ : SeqSet M (Bool × Bool)) = 1 ∧
    upperV R (⟨fun _ => True, by internal⟩ : SeqSet M (Bool × Bool)) = 1 :=
  value_one ⟨fun _ => false, by internal⟩ fun _ _ => trivial

/-- No play: value `0`. -/
example : lowerV R (⟨fun _ => False, by internal⟩ : SeqSet M (Bool × Bool)) = 0 ∧
    upperV R (⟨fun _ => False, by internal⟩ : SeqSet M (Bool × Bool)) = 0 :=
  value_zero ⟨fun _ => false, by internal⟩ fun _ _ h => h

/-- `a₀ = 1`: value `1`. -/
example : lowerV R (⟨fun z => (z 0).1 = true, by internal⟩ : SeqSet M (Bool × Bool)) = 1 ∧
    upperV R (⟨fun z => (z 0).1 = true, by internal⟩ : SeqSet M (Bool × Bool)) = 1 :=
  value_one ⟨fun _ => true, by internal⟩ fun _ hz => hz 0

/-- `b₀ = 1`: value `0`. -/
example : lowerV R (⟨fun z => (z 0).2 = true, by internal⟩ : SeqSet M (Bool × Bool)) = 0 ∧
    upperV R (⟨fun z => (z 0).2 = true, by internal⟩ : SeqSet M (Bool × Bool)) = 0 :=
  value_zero ⟨fun _ => false, by internal⟩ fun z hz h => by
    have h₁ : (z 0).2 = true := h
    rw [hz 0] at h₁; cases h₁

/-- The bits of the last round of a history. -/
noncomputable def lastPair (h : Str M (Bool × Bool)) : Bool × Bool :=
  srec (false, false) ⟨fun p => p.1.2, by internal⟩ h

lemma lastPair_internal : Internal M (lastPair (M := M)) := by unfold lastPair; internal

lemma lastPair_res_one (z : Seq M (Bool × Bool)) : lastPair (res z 1) = z 0 := by
  have : res z (0 + 1) = res z 0 ⌢ z 0 := res_succ z 0
  rw [zero_add] at this
  rw [this]; exact srec_snoc _ _

/-- `a₁ = b₀`: value `1`, since I sees `b₀` before choosing `a₁`. -/
example : lowerV R (⟨fun z => (z 1).1 = (z 0).2, by internal⟩ : SeqSet M (Bool × Bool)) = 1 ∧
    upperV R (⟨fun z => (z 1).1 = (z 0).2, by internal⟩ : SeqSet M (Bool × Bool)) = 1 :=
  value_one ⟨fun h => (lastPair h).2, lastPair_internal.snd⟩ fun z hz => by
    have h₁ : (z 1).1 = (lastPair (res z 1)).2 := hz 1
    rw [lastPair_res_one] at h₁; exact h₁

/-- `a₀ = b₁`: value `0`, since II sees `a₀` before choosing `b₁`. -/
example : lowerV R (⟨fun z => (z 0).1 = (z 1).2, by internal⟩ : SeqSet M (Bool × Bool)) = 0 ∧
    upperV R (⟨fun z => (z 0).1 = (z 1).2, by internal⟩ : SeqSet M (Bool × Bool)) = 0 :=
  value_zero ⟨fun h => !(lastPair h).1, lastPair_internal.fst.bnot⟩ fun z hz h => by
    have h₁ : (z 1).2 = !(lastPair (res z 1)).1 := hz 1
    have h₂ : (z 0).1 = (z 1).2 := h
    rw [lastPair_res_one, ← h₂] at h₁
    cases h₃ : (z 0).1 <;> simp [h₃] at h₁

/-- `a₀ = b₀`: value `1/2`, since the two bits are chosen simultaneously. -/
theorem value_half : lowerV R (⟨fun z => (z 0).1 = (z 0).2, by internal⟩ :
      SeqSet M (Bool × Bool)) = 1 / 2 ∧
    upperV R (⟨fun z => (z 0).1 = (z 0).2, by internal⟩ : SeqSet M (Bool × Bool)) = 1 / 2 := by
  classical
  -- each player chooses each bit with probability `1/2`
  let γ : IFun M (Str M (Bool × Bool) × Bool) R := ⟨fun _ => 1 / 2, .const _⟩
  have hγ : IsBeh γ := ⟨fun _ _ => by norm_num [γ], fun _ => by norm_num [γ]⟩
  -- the histories whose first round has the property `Q`
  have key : ∀ (κ : IFun M (Str M (Bool × Bool) × (Bool × Bool)) R), IsKer κ →
      ∀ Q : IFun M (Bool × Bool) Prop, 1 / 2 ≤ ∑ x, κ (Str.nil, x) * (if Q x then 1 else 0) →
      ∀ A : SeqSet M (Bool × Bool), (∀ z, Q (z 0) → A z) → 1 / 2 ≤ iw κ A Str.nil := by
    intro κ hκ Q hQ A hA
    let T : IFun M (Str M (Bool × Bool)) Prop := ⟨fun h => srec True
      ⟨fun p => p.2 ∧ (p.1.1 = Str.nil → Q p.1.2), by internal⟩ h, by internal⟩
    have T_nil : T Str.nil := by simp [T]
    have T_snoc : ∀ h x, T (h ⌢ x) ↔ T h ∧ (h = Str.nil → Q x) := fun h x => by simp [T]
    have hT : IsTree T := fun h x h' => ((T_snoc h x).1 h').1
    refine le_iw_of_tree hκ hT (fun z hz _ => hA z ?_) fun k => ?_
    · have := hz (0 + 1)
      rw [res_succ, T_snoc, res_zero] at this
      exact this.2 rfl
    · -- after the first round the property `T` persists
      have persist : ∀ k : N M, ∀ h : Str M (Bool × Bool), h ≠ Str.nil → T h →
          Ex κ (ind R T) k h = 1 := fun k => by
        induction k using N.ind with
        | hP => internal
        | zero => intro h _ hh; rw [Ex_zero, ind_pos hh]
        | succ k ih =>
          intro h hn hh
          rw [Ex_succ, ← hκ.sum_one h]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ih _ (Str.snoc_ne_nil h x) ((T_snoc h x).2 ⟨hh, fun h' => absurd h' hn⟩), mul_one]
      refine le_trans ?_ (Ex_ind_succ_le hκ hT k _)
      rw [Ex_succ]
      refine hQ.trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hκ.nonneg _ _))
      by_cases hx : Q x
      · rw [persist k _ (Str.snoc_ne_nil _ _) ((T_snoc _ _).2 ⟨T_nil, fun _ => hx⟩)]; simp [hx]
      · simp only [hx, ite_false]; exact Ex_nonneg hκ (ind_nonneg _) _ _
  refine value_of_guarantees hγ hγ (fun β hβ => ?_) fun α hα => ?_
  · refine key _ (pairKer_isKer hγ hβ) ⟨fun x => x.1 = x.2, by internal⟩ ?_ _ fun z h => h
    have := hβ.sum_one Str.nil
    simp only [pairKer_apply, Fintype.sum_prod_type, Fintype.sum_bool, γ, IFun.coe_mk]
    simp
    linarith
  · have h₁ := key _ (pairKer_isKer hα hγ) ⟨fun x => x.1 ≠ x.2, by internal⟩ ?_
      (compl ⟨fun z => (z 0).1 = (z 0).2, by internal⟩) fun z h => h
    · linarith
    have := hα.sum_one Str.nil
    simp only [pairKer_apply, Fintype.sum_prod_type, Fintype.sum_bool, γ, IFun.coe_mk]
    simp
    linarith

/-- The value of `a₀ = b₀` in terms of the official definitions only. -/
theorem official_half {K : FieldData M} (hK : IsRealField K) {Z E z v : M} (hZ : IsMoves Z)
    (hz : IsEmp z) (hE : ∀ p, p ε E ↔ IsPlay p Z ∧ ∃ d a, App p z d ∧ IsOPair d a a) :
    (IsLowerValue K Z E v ↔ v ε K.R ∧ App₂ K.add v v K.one) ∧
    (IsUpperValue K Z E v ↔ v ε K.R ∧ App₂ K.add v v K.one) := by
  obtain ⟨_, _, _, hR, _⟩ := exists_represents hK
  obtain rfl := isMoves_iff.1 hZ
  obtain rfl := isEmp_iff.1 hz
  have hc := exists_codes (X := Bool × Bool) (F := E) fun p hp => ((hE p).1 hp).1
  have e : memSet (Seq M (Bool × Bool)) E = ⟨fun z => (z 0).1 = (z 0).2, by internal⟩ := by
    ext x
    change ICode.code (V := M) x ε E ↔ _
    rw [hE]
    constructor
    · rintro ⟨-, d, a, hd, ha⟩
      rw [← N.code_zero, app_code_iff] at hd
      obtain ⟨n, hn, rfl⟩ := hd
      rw [← code_eq_iff.1 hn, isOPair_iff] at ha
      obtain ⟨h₁, h₂⟩ := kpair_iff.1 ((code_pair _ _).symm.trans ha)
      exact code_eq_iff.1 (h₁.trans h₂.symm)
    · intro h
      refine ⟨isPlay_iff_code.2 ⟨x, rfl⟩, ICode.code (V := M) (x 0), ICode.code (V := M) (x 0).1,
        ?_, ?_⟩
      · rw [← N.code_zero]; exact app_code.2 rfl
      · rw [isOPair_iff]
        have : ICode.code (V := M) (x 0) = ⟨ICode.code (x 0).1, ICode.code (x 0).2⟩ₖ := rfl
        rw [this, ← show (x 0).1 = (x 0).2 from h]
  have half : ∀ v, v = ICode.code (V := M) (1 / 2 : El K.R) ↔ v ε K.R ∧ App₂ K.add v v K.one := by
    intro v
    constructor
    · rintro rfl
      refine ⟨hR.mem_iff.2 ⟨_, rfl⟩, ?_⟩
      rw [hR.one, hR.add]; norm_num
    · rintro ⟨h, h'⟩
      obtain ⟨a, rfl⟩ := hR.mem_iff.1 h
      rw [hR.one, hR.add] at h'
      congr 1; linarith
  obtain ⟨l, r⟩ := value_half (M := M) (R := El K.R)
  constructor
  · rw [isLowerValue_iff hR hc, e, l]; exact half v
  · rw [isUpperValue_iff hR hc, e, r]; exact half v

/-! ### Determinacy -/

/-- The two alternatives of `Determined` exclude each other: some play follows both strategies. -/
theorem determined_exclusive {w A : M} (hw : IsOmega w) :
    ¬ ((∃ σ, IsStrategy σ w ∧ ∀ p, IsPlay p w → FollowsI σ p → p ε A) ∧
       (∃ τ, IsStrategy τ w ∧ ∀ p, IsPlay p w → FollowsII τ p → ¬ p ε A)) := by
  classical
  rintro ⟨⟨σ, hσ, h₁⟩, τ, hτ, h₂⟩
  obtain rfl := isOmega_iff.1 hw
  obtain ⟨s, rfl⟩ := (ICode.mem_carrier (V := M) (α := IFun M (Str M (N M)) (N M)) σ).1
    (isStrategy_iff.1 hσ)
  obtain ⟨t, rfl⟩ := (ICode.mem_carrier (V := M) (α := IFun M (Str M (N M)) (N M)) τ).1
    (isStrategy_iff.1 hτ)
  obtain ⟨x, hx⟩ := exists_follow (V := M)
    (⟨fun h => if turn h = true then s h else t h, by internal⟩ : IFun M (Str M (N M)) (N M))
  have hn : ∀ n : N M, IsEvenNat (ICode.code (V := M) n) ↔ turn (res x n) = true := fun n => by
    have := isEvenNat_iff (s := res x n)
    rwa [len_res] at this
  have hp : IsPlay (ICode.code (V := M) x) (ω : M) := isPlay_iff_code.2 ⟨x, rfl⟩
  refine h₂ _ hp (fun w n hw hn' he => ?_) (h₁ _ hp fun w n hw hn' he => ?_)
  · obtain rfl := isOmega_iff.1 hw
    obtain ⟨n, rfl⟩ := exists_code' (X := N M) hn'
    have := hx n
    rw [hn] at he
    simp only [IFun.coe_mk, he, ite_false, Bool.false_eq_true] at this
    exact followsAt_iff.2 this
  · obtain rfl := isOmega_iff.1 hw
    obtain ⟨n, rfl⟩ := exists_code' (X := N M) hn'
    have := hx n
    rw [hn] at he
    simp only [IFun.coe_mk, he, ite_true] at this
    exact followsAt_iff.2 this

end Blackwell
