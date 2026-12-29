import Blackwell.Kernels

/-!
# Strategies and games in a model

Behavioral strategies, simultaneous and alternating play, and the form in which binary Blackwell
determinacy is used (`Interface`). Bits are elements of `Bool`; `false` is `0` and `true` is `1`.
In a pair of bits the first coordinate belongs to player I.
-/

universe u v w

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option linter.unusedSectionVars false

section
variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
variable {X : Type w} [ICode V X] {α : Type*} [ICode V α]

/-- The complement of a set of plays. -/
def compl (A : SeqSet V X) : SeqSet V X := ⟨fun z => ¬ A z, by internal⟩

@[simp] lemma compl_apply (A : SeqSet V X) (z : Seq V X) : compl A z ↔ ¬ A z := Iff.rfl

/-- A behavioral strategy with histories in `X^{<ω}`: `α(h, a)` is the probability of the bit `a`
after the history `h`. -/
structure IsBeh (α : IFun V (Str V X × Bool) R) : Prop where
  nonneg : ∀ h a, 0 ≤ α (h, a)
  sum_one : ∀ h, α (h, false) + α (h, true) = 1

lemma IsBeh.le_one {α : IFun V (Str V X × Bool) R} (hα : IsBeh α) (h : Str V X) (a : Bool) :
    α (h, a) ≤ 1 := by
  have h₁ := hα.nonneg h false
  have h₂ := hα.nonneg h true
  have h₃ := hα.sum_one h
  cases a <;> linarith

/-- The strategy that plays the bit `r(h)` after `h`. -/
noncomputable def pureB (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R]
    [IReal V R] (r : IFun V (Str V X) Bool) : IFun V (Str V X × Bool) R :=
  ⟨fun p => if p.2 = r p.1 then 1 else 0, by internal⟩

lemma pureB_apply (r : IFun V (Str V X) Bool) (h : Str V X) (a : Bool) :
    pureB R r (h, a) = if a = r h then 1 else 0 := rfl

lemma pureB_isBeh (r : IFun V (Str V X) Bool) : IsBeh (pureB R r) where
  nonneg h a := by rw [pureB_apply]; split_ifs <;> simp
  sum_one h := by simp only [pureB_apply]; cases r h <;> simp

lemma eq_of_pureB_ne_zero {r : IFun V (Str V X) Bool} {h : Str V X} {a : Bool}
    (ha : pureB R r (h, a) ≠ 0) : a = r h := by
  by_contra hn; exact ha (by simp [pureB_apply, hn])

/-- Simultaneous play: the probability of the pair `(a, b)` is `α(h, a) · β(h, b)`. -/
noncomputable def pairKer (α β : IFun V (Str V (Bool × Bool) × Bool) R) :
    IFun V (Str V (Bool × Bool) × (Bool × Bool)) R :=
  ⟨fun p => α (p.1, p.2.1) * β (p.1, p.2.2), by internal⟩

lemma pairKer_apply (α β : IFun V (Str V (Bool × Bool) × Bool) R) (h : Str V (Bool × Bool))
    (x : Bool × Bool) : pairKer α β (h, x) = α (h, x.1) * β (h, x.2) := rfl

lemma pairKer_isKer {α β : IFun V (Str V (Bool × Bool) × Bool) R} (hα : IsBeh α) (hβ : IsBeh β) :
    IsKer (pairKer α β) where
  nonneg h x := mul_nonneg (hα.nonneg _ _) (hβ.nonneg _ _)
  sum_one h := by
    simp only [pairKer, IFun.coe_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    linear_combination (α (h, true) + α (h, false)) * hβ.sum_one h + hα.sum_one h

/-- `true` if player I moves after `s`, that is, if the length of `s` is even. -/
noncomputable def turn (s : Str V X) : Bool := srec true ⟨fun p => !p.2, by internal⟩ s

lemma Internal.turn {f : α → Str V X} (hf : Internal V f) : Internal V fun x => turn (f x) := by
  unfold Blackwell.turn; internal

attribute [internal] Internal.turn

@[simp] lemma turn_nil : turn (Str.nil : Str V X) = true := srec_nil

@[simp] lemma turn_snoc (s : Str V X) (x : X) : turn (s ⌢ x) = !turn s := srec_snoc s x

open Classical in
/-- Alternating play: `σ` for the player `J` (`true` is I), `ρ` for the other player. -/
noncomputable def altKer (J : Bool) (σ ρ : IFun V (Str V Bool × Bool) R) :
    IFun V (Str V Bool × Bool) R :=
  ⟨fun p => if turn p.1 = J then σ p else ρ p, by internal⟩

open Classical in
lemma altKer_apply (J : Bool) (σ ρ : IFun V (Str V Bool × Bool) R) (s : Str V Bool) (a : Bool) :
    altKer J σ ρ (s, a) = if turn s = J then σ (s, a) else ρ (s, a) := rfl

lemma altKer_isKer {J : Bool} {σ ρ : IFun V (Str V Bool × Bool) R} (hσ : IsBeh σ)
    (hρ : IsBeh ρ) : IsKer (altKer J σ ρ) where
  nonneg h a := by rw [altKer_apply]; split_ifs; exacts [hσ.nonneg _ _, hρ.nonneg _ _]
  sum_one h := by
    simp only [altKer_apply, Fintype.sum_bool]
    split_ifs
    · rw [add_comm]; exact hσ.sum_one h
    · rw [add_comm]; exact hρ.sum_one h

/-- `J` has a pure strategy `γ` such that every play following it lies in `W`. -/
def PureWin (J : Bool) (W : SeqSet V X) : Prop :=
  ∃ γ : IFun V (Str V X) X, ∀ x : Seq V X,
    (∀ n, turn (res x n) = J → x n = γ (res x n)) → W x

/-- `J` has a behavioral strategy with inner weight above `15/16` against every opponent. -/
def Strong (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]
    (J : Bool) (W : SeqSet V Bool) : Prop :=
  ∃ σ : IFun V (Str V Bool × Bool) R, IsBeh σ ∧
    ∀ ρ, IsBeh ρ → 15 / 16 < iw (altKer J σ ρ) W Str.nil

end

variable (V : Type u) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode V R] [IReal V R]

/-- Binary Blackwell determinacy in the form in which it is used. For each winning set `E` there is
a number `v`, the value, such that for each `ε > 0` player I has a strategy with inner weight of `E`
above `v - ε` against all strategies of II, and II has a strategy with inner weight of the
complement above `1 - v - ε` against all strategies of I. -/
def Interface : Prop :=
  ∀ E : SeqSet V (Bool × Bool), ∃ v : R, ∀ ε > 0,
    (∃ α, IsBeh α ∧ ∀ β, IsBeh β → v - ε < iw (pairKer α β) E Str.nil) ∧
    (∃ β, IsBeh β ∧ ∀ α, IsBeh α → 1 - v - ε < iw (pairKer α β) (compl E) Str.nil)

variable {V R}

/-- If I has a good response to every strategy of II, then by determinacy I has one strategy that is
good against all of them. -/
theorem Interface.uniform (hI : Interface V R) {E : SeqSet V (Bool × Bool)} {b : R}
    (h : ∀ β : IFun V (Str V (Bool × Bool) × Bool) R, IsBeh β → ∀ ε > 0,
      ∃ α, IsBeh α ∧ b - ε < iw (pairKer α β) E Str.nil) {t : R} (ht : t < b) :
    ∃ α : IFun V (Str V (Bool × Bool) × Bool) R, IsBeh α ∧
      ∀ β, IsBeh β → t < iw (pairKer α β) E Str.nil := by
  obtain ⟨v, hv⟩ := hI E
  have hbv : b ≤ v := by
    by_contra hn
    push Not at hn
    have hε : 0 < (b - v) / 4 := by linarith
    obtain ⟨-, β, hβ, hβ'⟩ := hv _ hε
    obtain ⟨α, hα, hα'⟩ := h β hβ _ hε
    have := iw_add_le_one (pairKer_isKer hα hβ) (A := E) (B := compl E) Str.nil
      fun z hz => hz.2 hz.1
    linarith [hβ' α hα]
  obtain ⟨⟨α, hα, hα'⟩, -⟩ := hv (b - t) (by linarith)
  exact ⟨α, hα, fun β hβ => by linarith [hα' β hβ]⟩

end Blackwell
