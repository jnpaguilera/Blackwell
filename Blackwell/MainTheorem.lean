import Blackwell.Derivation
import Blackwell.GameValues

/-!
# The main theorem

Binary Blackwell determinacy is the assertion that every Blackwell game in which the two players
choose bits simultaneously has a value, where the values are computed with inner and outer
probabilities as defined in `Blackwell.BlackwellGames`. In ZF it implies the axiom of determinacy
for games on the natural numbers.

The theorem is proved for arbitrary models of ZF, which may be ill-founded and have nonstandard
natural numbers: `determinacyStatement`. By the completeness theorem of first-order logic, as proved
in the Foundation library, the implication is derivable from the axioms of ZF:
`zf_derives_determinacy`.

The hypothesis is used only for one complete ordered field `K` of the model; see
`ad_of_blackwellIn`. Such a field exists in every model of ZF (`exists_realField`).

The converse, that the axiom of determinacy implies Blackwell determinacy, is due to D. A. Martin,
*The determinacy of Blackwell games*. The question whether Blackwell determinacy implies the axiom
of determinacy is discussed by B. Löwe, *The simulation technique and its applications to infinitary
combinatorics under the axiom of Blackwell determinacy*, and by D. Ikegami and W. H. Woodin, *The
axiom of real determinacy and the axiom of real Blackwell determinacy*.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Blackwell.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The determinacy hypothesis for one complete ordered field, for the type of its elements. -/
lemma exists_interface {K : FieldData M} (hK : IsRealField K) (h : BlackwellIn K) :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R) (_ : ICode M R)
      (_ : IReal M R), Interface M R := by
  obtain ⟨F, O, I, hR, hI⟩ := exists_represents hK
  exact ⟨El K.R, F, O, I, _, hI, interface_of_blackwellIn hR h⟩

/-! ### Determinacy -/

/-- `n` is even in the sense of `M` if and only if player I moves after `n` moves. -/
lemma isEvenNat_iff {X : Type v} [ICode M X] {s : Str M X} :
    IsEvenNat (ICode.code (V := M) s.len) ↔ turn s = true := by
  constructor
  · rintro ⟨w, e, z, hw, -, hz, hz', hn, h⟩
    obtain rfl := isEmp_iff.1 hz
    have key : ∀ t : Str M X, t.len ≤ s.len →
        (ICode.code (V := M) t.len ∈ e ↔ turn t = true) := fun t => by
      have hint : Internal M fun n : N M => ICode.code (V := M) n ∈ e :=
        internal_prop_iff.2 ⟨e, fun _ => Iff.rfl⟩
      have hint' : Internal M fun t : Str M X => ICode.code (V := M) t.len ∈ e :=
        hint.comp (g := fun t : Str M X => t.len) (by internal)
      induction t using Str.ind with
      | hP => internal
      | nil => intro _; rw [Str.len_nil, turn_nil]; exact iff_of_true hz' rfl
      | snoc t x ih =>
        intro ht
        rw [Str.len_snoc] at ht ⊢
        have ht' : t.len < s.len := N.lt_iff_add_one_le.2 ht
        have h₁ := h (ICode.code t.len) (ICode.code (t.len + 1)) (N.code_mem_code.2 ht')
          (isSucc_iff.2 (by rw [← N.succ_eq]; rfl))
        rw [turn_snoc]
        refine h₁.trans ?_
        rw [mem_iff_mem, ih ht'.le]; cases turn t <;> simp
    exact (key s le_rfl).1 hn
  · intro hs
    let e₀ : IFun M (N M) Prop := ⟨fun n => ∃ t : Str M Bool, t.len = n ∧ turn t = true,
      by internal⟩
    obtain ⟨e, he⟩ := exists_codeSet e₀
    have he' : ∀ t : Str M Bool, ICode.code (V := M) t.len ε e ↔ turn t = true := fun t => by
      rw [he]
      constructor
      · rintro ⟨n, hn, t', ht', h⟩
        rwa [turn_eq_of_len ((code_eq_iff.1 hn).trans ht'.symm)]
      · exact fun h => ⟨_, rfl, t, rfl, h⟩
    have ex : ∀ n : N M, ∃ t : Str M Bool, t.len = n := fun n =>
      ⟨res ⟨fun _ => false, by internal⟩ n, len_res _ _⟩
    refine ⟨ω, e, ∅, isOmega_iff.2 rfl, s.len.2, isEmp_iff.2 rfl, ?_, ?_, fun k k' hk hk' => ?_⟩
    · have := (he' Str.nil).2 turn_nil
      rwa [Str.len_nil] at this
    · obtain ⟨t, ht⟩ := ex s.len
      rw [← ht, he', turn_eq_of_len ht]; exact hs
    · obtain ⟨i, -, rfl⟩ := exists_lt_of_mem hk
      obtain ⟨t, rfl⟩ := ex i
      obtain rfl : k' = ICode.code (t ⌢ false).len := by
        rw [isSucc_iff.1 hk', Str.len_snoc, ← N.succ_eq]; rfl
      rw [he', he', turn_snoc]; cases turn t <;> simp

/-- The play `x` follows the strategy `γ` at place `n`, in the sense of `M`, if and only if
`x(n) = γ(x ↾ n)`. -/
lemma followsAt_iff {γ : IFun M (Str M (N M)) (N M)} {x : Seq M (N M)} {n : N M} :
    FollowsAt (ICode.code (V := M) γ) (ICode.code x) (ICode.code n) ↔ x n = γ (res x n) := by
  constructor
  · rintro ⟨s, y, hs, hy, hx⟩
    obtain rfl := isRestr_code.1 hs
    obtain ⟨t, ht, rfl⟩ := app_code_iff.1 hy
    rw [code_eq_iff.1 ht, ← app_code.1 hx]
  · intro h
    exact ⟨_, _, isRestr_code.2 rfl, app_code.2 rfl, app_code.2 h.symm⟩

/-- In a model of ZF, if every binary Blackwell game has a value, computed in some complete ordered
field, then the axiom of determinacy holds. -/
theorem ad_of_blackwellIn {K : FieldData M} (hK : IsRealField K) (h : BlackwellIn K) : AD M := by
  obtain ⟨R, _, _, _, _, _, hI⟩ := exists_interface hK h
  intro w A hw _
  obtain rfl := isOmega_iff.1 hw
  have hσ : ∀ γ : IFun M (Str M (N M)) (N M), IsStrategy (ICode.code (V := M) γ) (ω : M) :=
    fun γ => isStrategy_iff.2 (code_mem γ)
  have hn : ∀ (x : Seq M (N M)) (n : N M),
      IsEvenNat (ICode.code (V := M) n) ↔ turn (res x n) = true := fun x n => by
    have := isEvenNat_iff (s := res x n)
    rwa [len_res] at this
  rcases determinacy_omega hI (memSet (Seq M (N M)) A) with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
  · refine .inl ⟨_, hσ γ, fun p hp hf => ?_⟩
    obtain ⟨x, rfl⟩ := isPlay_iff_code.1 (show IsPlay p (ICode.carrier (V := M) (N M)) from hp)
    exact hγ x fun n h' => followsAt_iff.1
      (hf ω (ICode.code n) (isOmega_iff.2 rfl) n.2 ((hn x n).2 h'))
  · refine .inr ⟨_, hσ γ, fun p hp hf => ?_⟩
    obtain ⟨x, rfl⟩ := isPlay_iff_code.1 (show IsPlay p (ICode.carrier (V := M) (N M)) from hp)
    exact hγ x fun n h' => followsAt_iff.1
      (hf ω (ICode.code n) (isOmega_iff.2 rfl) n.2 (by rw [hn x n, h']; simp))

/-! ### The final statement -/

/-- Every structure that satisfies the axioms of ZF contains a complete ordered field, so the
hypothesis `BlackwellDet` is about at least one such field. -/
theorem exists_realField_of_ZF {M : Type u} [setLang.Structure M] [Nonempty M] (hM : M ⊨ ZF) :
    ∃ K : FieldData M, IsRealField K := by
  have := ToFoundation.models_ZF hM
  exact exists_realField

/-- **The main theorem.** In every model of ZF, binary Blackwell determinacy implies the axiom of
determinacy. -/
theorem determinacyStatement : DeterminacyStatement.{u} := fun M _ _ hM h => by
  have := ToFoundation.models_ZF hM
  obtain ⟨K, hK⟩ := exists_realField (M := M)
  exact ad_of_blackwellIn hK (h K hK)

/-- **The derivation.** ZF proves that binary Blackwell determinacy implies the axiom of
determinacy. -/
theorem zf_derives_determinacy :
    𝗭𝗙 ⊢ ToFoundation.toSentence (ToFoundation.implication adSentence) :=
  ToFoundation.determinacyStatement_iff_derivable.1 determinacyStatement

end Blackwell
