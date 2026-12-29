import Blackwell.Values

/-!
# Inner weights and values of games, evaluated

Continuation of `Blackwell.Values`. For a complete ordered field `K` of a model `M` of ZF, inner and
outer weights and the lower and upper value of a game always exist and are unique.

* `isInnerWeight_iff`: the inner weight of `A`, defined with closed sets, is `iw κ A ∅`;
* `isLowerValue_iff`, `isUpperValue_iff`: the values are the numbers `lowerV E` and `upperV E`;
* `lowerV_le_upperV`: the lower value is at most the upper value;
* `blackwellIn_iff`: `BlackwellIn K` says that `lowerV E = upperV E` for every set `E` of plays;
* `interface_of_blackwellIn`: the form in which determinacy is used in the proofs.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Blackwell.ToFoundation

set_option linter.unusedSectionVars false

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "c" => ICode.code (V := M)
local notation "C" => ICode.carrier (V := M)

/-! ### Closed sets -/

section
variable {X : Type} [ICode M X]

/-- Every set of plays of `M` is the set of codes of the plays with an internal property. -/
lemma exists_codes {F : M} (hF : ∀ x, x ε F → IsPlay x (C X)) : Codes F (memSet (Seq M X) F) :=
  fun x => ⟨fun h => by
    obtain ⟨z, rfl⟩ := isPlay_iff_code.1 (hF x h)
    exact ⟨z, rfl, h⟩, by rintro ⟨z, rfl, h⟩; exact h⟩

lemma Codes.apply {S : M} {P : X → Prop} (h : Codes S P) (a : X) : c a ε S ↔ P a := by
  rw [h]
  constructor
  · rintro ⟨b, hb, h'⟩; rwa [code_eq_iff.1 hb]
  · exact fun h' => ⟨a, rfl, h'⟩

lemma isClosedSet_iff {F : M} {F' : SeqSet M X} (hF : Codes F F') :
    IsClosedSet (C X) F ↔ IsClosedSeq F' := by
  have hF' : ∀ z : Seq M X, c z ε F ↔ F' z := fun z => by
    rw [hF]
    exact ⟨fun ⟨b, hb, h⟩ => by rwa [code_eq_iff.1 hb], fun h => ⟨z, rfl, h⟩⟩
  constructor
  · rintro ⟨-, h⟩ z hz
    obtain ⟨w, n, s, hw, hn, hs, h'⟩ := h (c z) (isPlay_iff_code.2 ⟨z, rfl⟩) (mt (hF' z).1 hz)
    obtain rfl := isOmega_iff.1 hw
    obtain ⟨n, rfl⟩ := exists_code' (X := N M) hn
    obtain rfl := isRestr_code.1 hs
    exact ⟨n, fun y hy hyz => h' (c y) ((hF' y).2 hy) (isRestr_code.2 (by rw [hyz]))⟩
  · intro h
    refine ⟨fun x hx => ?_, fun x hx hx' => ?_⟩
    · obtain ⟨z, rfl, -⟩ := (hF x).1 hx
      exact isPlay_iff_code.2 ⟨z, rfl⟩
    · obtain ⟨z, rfl⟩ := isPlay_iff_code.1 hx
      obtain ⟨n, hn⟩ := h z (mt (hF' z).2 hx')
      refine ⟨ω, c n, c (res z n), isOmega_iff.2 rfl, n.2, isRestr_code.2 rfl, fun y hy hy' => ?_⟩
      obtain ⟨y, rfl, hy₁⟩ := (hF y).1 hy
      exact hn y hy₁ (code_eq_iff.1 (isRestr_code.1 hy')).symm

lemma isLevel_iff {F D : M} {F' : SeqSet M X} (hF : Codes F F') {m : N M} :
    IsLevel F (c m) D ↔ Codes D fun s : Str M X => segments F' s ∧ s.len = m := by
  refine forall_congr' fun s => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨x, hx, hs⟩
    obtain ⟨z, rfl, hz⟩ := (hF x).1 hx
    exact ⟨res z m, isRestr_code.1 hs, ⟨z, hz, by rw [len_res]⟩, len_res _ _⟩
  · rintro ⟨t, rfl, ⟨z, hz, ht⟩, rfl⟩
    exact ⟨c z, (hF _).2 ⟨z, rfl, hz⟩, isRestr_code.2 (by rw [ht])⟩

end

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode M R] [IReal M R]
variable {K : FieldData M} (hK : Represents K R)
include hK

/-- The weight of a closed set exists, is unique, and is the limit of the weights of its levels. -/
lemma isClosedWeight_iff {X : Type} [ICode M X] [Fintype X] {κ : IFun M (Str M X × X) R}
    (hκ : IsKer κ) {F : M} {F' : SeqSet M X} (hF : Codes F F') {r : M} :
    IsClosedWeight K (c (⟨fun s => wt κ s, by internal⟩ : IFun M (Str M X) R)) F r ↔
      r = c (lim κ (segments F') Str.nil) := by
  refine exists_isGlb_iff hK (P := fun a => ∃ m, a = Ex κ (ind R (segments F')) m Str.nil)
    (by internal) (fun x => ?_) ⟨?_, fun b hb => (lim_spec hκ _ _).2 b fun k => hb ⟨k, rfl⟩⟩
  · constructor
    · rintro ⟨v, m, D, hv, hm, hD, hx⟩
      obtain rfl := isOmega_iff.1 hv
      obtain ⟨m, rfl⟩ := exists_code' (X := N M) hm
      exact ⟨_, (isFinSum_iff hK ((isLevel_iff hF).1 hD)).1 hx, m, levelSum_wt _ _ _⟩
    · rintro ⟨a, rfl, m, rfl⟩
      obtain ⟨D, hD⟩ := exists_codeSet
        (⟨fun s => segments F' s ∧ s.len = m, by internal⟩ : IFun M (Str M X) Prop)
      exact ⟨ω, c m, D, isOmega_iff.2 rfl, m.2, (isLevel_iff hF).2 hD,
        (isFinSum_iff hK hD).2 (by rw [levelSum_wt])⟩
  · rintro _ ⟨k, rfl⟩; exact (lim_spec hκ _ _).1 k

/-- **Inner weights.** The inner weight of a set of plays, defined with closed sets, exists, is
unique, and is the supremum over certificates. -/
theorem isInnerWeight_iff {X : Type} [ICode M X] [Fintype X] {κ : IFun M (Str M X × X) R}
    (hκ : IsKer κ) {A : M} {A' : SeqSet M X} (hA : Codes A A') {r : M} :
    IsInnerWeight K (C X) (c (⟨fun s => wt κ s, by internal⟩ : IFun M (Str M X) R)) A r ↔
      r = c (iw κ A' Str.nil) := by
  refine exists_isLub_iff hK (P := fun a => ∃ F : SeqSet M X, (∀ z, F z → A' z) ∧ IsClosedSeq F ∧
    a = lim κ (segments F) Str.nil) (by internal) (fun x => ?_) (isLUB_iw hκ A')
  constructor
  · rintro ⟨F, hFA, hF, hx⟩
    have hF' := exists_codes hF.1
    refine ⟨_, (isClosedWeight_iff hK hκ hF').1 hx, _, fun z hz => ?_,
      (isClosedSet_iff hF').1 hF, rfl⟩
    obtain ⟨y, hy, h⟩ := (hA _).1 (hFA _ ((hF' _).2 ⟨z, rfl, hz⟩))
    rwa [code_eq_iff.1 hy]
  · rintro ⟨a, rfl, F', hFA, hF, rfl⟩
    obtain ⟨F, hF'⟩ := exists_codeSet F'
    refine ⟨F, fun x hx => ?_, (isClosedSet_iff hF').2 hF, (isClosedWeight_iff hK hκ hF').2 rfl⟩
    obtain ⟨z, rfl, hz⟩ := (hF' x).1 hx
    exact (hA _).2 ⟨z, rfl, hFA z hz⟩

lemma isOuterWeight_iff {X : Type} [ICode M X] [Fintype X] {κ : IFun M (Str M X × X) R}
    (hκ : IsKer κ) {A : M} {A' : SeqSet M X} (hA : Codes A A') {r : M} :
    IsOuterWeight K (C X) (c (⟨fun s => wt κ s, by internal⟩ : IFun M (Str M X) R)) A r ↔
      r = c (1 - iw κ (compl A') Str.nil) := by
  have hC : ∀ B : M, (∀ p, p ε B ↔ IsPlay p (C X) ∧ ¬ p ε A) ↔ Codes B (compl A') := fun B => by
    refine forall_congr' fun p => iff_congr Iff.rfl ?_
    constructor
    · rintro ⟨hp, hp'⟩
      obtain ⟨z, rfl⟩ := isPlay_iff_code.1 hp
      exact ⟨z, rfl, fun hz => hp' ((hA _).2 ⟨z, rfl, hz⟩)⟩
    · rintro ⟨z, rfl, hz⟩
      refine ⟨isPlay_iff_code.2 ⟨z, rfl⟩, fun h => hz ?_⟩
      obtain ⟨y, hy, h'⟩ := (hA _).1 h
      rwa [code_eq_iff.1 hy]
  constructor
  · rintro ⟨B, x, hB, hx, hr, h⟩
    obtain rfl := (isInnerWeight_iff hK hκ ((hC B).1 hB)).1 hx
    obtain ⟨r, rfl⟩ := hK.mem_iff.1 hr
    rw [hK.one, hK.add] at h
    rw [← h, add_sub_cancel_right]
  · rintro rfl
    obtain ⟨B, hB⟩ := exists_codeSet (compl A')
    refine ⟨B, _, (hC B).2 hB, (isInnerWeight_iff hK hκ hB).2 rfl, hK.mem_iff.2 ⟨_, rfl⟩, ?_⟩
    rw [hK.one]; exact (hK.add _ _ _).2 (sub_add_cancel _ _)

/-! ### The values of a game -/

variable {E : M} {E' : SeqSet M (Bool × Bool)} (hE : Codes E E')
include hE

lemma isInnerProb_iff {α β : IFun M (Str M (Bool × Bool) × Bool) R} (hα : IsBeh α) (hβ : IsBeh β)
    {r : M} : IsInnerProb K (C (Bool × Bool)) (c (curry α)) (c (curry β)) E r ↔
      r = c (iw (pairKer α β) E' Str.nil) := by
  simp only [IsInnerProb, isPairWeight_iff hK, exists_eq_left]
  exact isInnerWeight_iff hK (pairKer_isKer hα hβ) hE

lemma isOuterProb_iff {α β : IFun M (Str M (Bool × Bool) × Bool) R} (hα : IsBeh α) (hβ : IsBeh β)
    {r : M} : IsOuterProb K (C (Bool × Bool)) (c (curry α)) (c (curry β)) E r ↔
      r = c (1 - iw (pairKer α β) (compl E') Str.nil) := by
  simp only [IsOuterProb, isPairWeight_iff hK, exists_eq_left]
  exact isOuterWeight_iff hK (pairKer_isKer hα hβ) hE

omit hK hE

lemma Internal.pairKer {γ : Type*} [ICode M γ]
    {f g : γ → IFun M (Str M (Bool × Bool) × Bool) R} (hf : Internal M f) (hg : Internal M g) :
    Internal M fun x => pairKer (f x) (g x) := by unfold Blackwell.pairKer; internal

lemma Internal.compl {γ : Type*} [ICode M γ] {X : Type*} [ICode M X] {f : γ → SeqSet M X}
    (hf : Internal M f) : Internal M fun x => compl (f x) := by
  unfold Blackwell.compl; internal

attribute [internal] Internal.pairKer Internal.compl

/-- What the strategy `α` of I guarantees: the infimum of the inner weights over all `β`. -/
noncomputable def guaranteeI (E : SeqSet M (Bool × Bool))
    (α : IFun M (Str M (Bool × Bool) × Bool) R) : R :=
  iinf fun x => ∃ β, IsBeh β ∧ x = iw (pairKer α β) E Str.nil

/-- What the strategy `β` of II allows: the supremum of the outer weights over all `α`. -/
noncomputable def guaranteeII (E : SeqSet M (Bool × Bool))
    (β : IFun M (Str M (Bool × Bool) × Bool) R) : R :=
  isup fun x => ∃ α, IsBeh α ∧ x = 1 - iw (pairKer α β) (compl E) Str.nil

lemma Internal.guaranteeI {γ : Type*} [ICode M γ] {E : γ → SeqSet M (Bool × Bool)}
    {f : γ → IFun M (Str M (Bool × Bool) × Bool) R} (hE : Internal M E) (hf : Internal M f) :
    Internal M fun x => guaranteeI (E x) (f x) := by unfold Blackwell.guaranteeI; internal

lemma Internal.guaranteeII {γ : Type*} [ICode M γ] {E : γ → SeqSet M (Bool × Bool)}
    {f : γ → IFun M (Str M (Bool × Bool) × Bool) R} (hE : Internal M E) (hf : Internal M f) :
    Internal M fun x => guaranteeII (E x) (f x) := by unfold Blackwell.guaranteeII; internal

attribute [internal] Internal.guaranteeI Internal.guaranteeII

variable (R) in
/-- The lower value of the game with winning set `E`. -/
noncomputable def lowerV (E : SeqSet M (Bool × Bool)) : R :=
  isup fun a => ∃ α, IsBeh α ∧ a = guaranteeI E α

variable (R) in
/-- The upper value of the game with winning set `E`. -/
noncomputable def upperV (E : SeqSet M (Bool × Bool)) : R :=
  iinf fun a => ∃ β, IsBeh β ∧ a = guaranteeII E β

/-- There is a behavioral strategy. -/
lemma exists_isBeh : ∃ α : IFun M (Str M (Bool × Bool) × Bool) R, IsBeh α :=
  ⟨pureB R ⟨fun _ => false, by internal⟩, pureB_isBeh _⟩

section spec
variable (E' : SeqSet M (Bool × Bool)) (α β : IFun M (Str M (Bool × Bool) × Bool) R)

lemma guaranteeI_spec : IsGLB {x : R | ∃ β, IsBeh β ∧ x = iw (pairKer α β) E' Str.nil}
    (guaranteeI E' α) := by
  obtain ⟨β, hβ⟩ := exists_isBeh (M := M) (R := R)
  obtain ⟨h₁, h₂⟩ := iinf_spec (V := M) (P := fun x : R => ∃ β, IsBeh β ∧
    x = iw (pairKer α β) E' Str.nil) (by internal) ⟨_, β, hβ, rfl⟩
    ⟨0, by rintro _ ⟨β, -, rfl⟩; exact iw_nonneg _ _ _⟩
  exact ⟨fun x hx => h₁ x hx, fun b hb => h₂ b fun x hx => hb hx⟩

lemma guaranteeII_spec : IsLUB {x : R | ∃ α, IsBeh α ∧
    x = 1 - iw (pairKer α β) (compl E') Str.nil} (guaranteeII E' β) := by
  obtain ⟨α, hα⟩ := exists_isBeh (M := M) (R := R)
  obtain ⟨h₁, h₂⟩ := isup_spec (V := M) (P := fun x : R => ∃ α, IsBeh α ∧
    x = 1 - iw (pairKer α β) (compl E') Str.nil) (by internal) ⟨_, α, hα, rfl⟩
    ⟨1, by rintro _ ⟨α, -, rfl⟩; linarith [iw_nonneg (pairKer α β) (compl E') Str.nil]⟩
  exact ⟨fun x hx => h₁ x hx, fun b hb => h₂ b fun x hx => hb hx⟩

lemma lowerV_spec : IsLUB {a : R | ∃ α, IsBeh α ∧ a = guaranteeI E' α} (lowerV R E') := by
  obtain ⟨β, hβ⟩ := exists_isBeh (M := M) (R := R)
  obtain ⟨h₁, h₂⟩ := isup_spec (V := M) (P := fun a : R => ∃ α, IsBeh α ∧ a = guaranteeI E' α)
    (by internal) ⟨_, β, hβ, rfl⟩ ⟨1, by
      rintro _ ⟨α, -, rfl⟩
      exact ((guaranteeI_spec E' α).1 ⟨β, hβ, rfl⟩).trans (iw_le_one _ _ _)⟩
  exact ⟨fun x hx => h₁ x hx, fun b hb => h₂ b fun x hx => hb hx⟩

lemma upperV_spec : IsGLB {a : R | ∃ β, IsBeh β ∧ a = guaranteeII E' β} (upperV R E') := by
  obtain ⟨α, hα⟩ := exists_isBeh (M := M) (R := R)
  obtain ⟨h₁, h₂⟩ := iinf_spec (V := M) (P := fun a : R => ∃ β, IsBeh β ∧ a = guaranteeII E' β)
    (by internal) ⟨_, α, hα, rfl⟩ ⟨0, by
      rintro _ ⟨β, -, rfl⟩
      exact (sub_nonneg.2 (iw_le_one _ _ _)).trans ((guaranteeII_spec E' β).1 ⟨α, hα, rfl⟩)⟩
  exact ⟨fun x hx => h₁ x hx, fun b hb => h₂ b fun x hx => hb hx⟩

end spec

include hK hE

/-- **The lower value** exists, is unique, and is `lowerV E`. -/
theorem isLowerValue_iff {v : M} :
    IsLowerValue K (C (Bool × Bool)) E v ↔ v = c (lowerV R E') := by
  refine exists_isLub_iff hK (P := fun a => ∃ α, IsBeh α ∧ a = guaranteeI E' α) (by internal)
    (fun a => ?_) (lowerV_spec E')
  have key : ∀ α : IFun M (Str M (Bool × Bool) × Bool) R, IsBeh α → ∀ a,
      (∃ B, (∀ x, x ε B ↔ ∃ β, IsBehavioral K (C (Bool × Bool)) β ∧
        IsInnerProb K (C (Bool × Bool)) (c (curry α)) β E x) ∧ IsGlb K B a) ↔
        a = c (guaranteeI E' α) := fun α hα a => by
    refine exists_isGlb_iff hK (P := fun x => ∃ β, IsBeh β ∧ x = iw (pairKer α β) E' Str.nil)
      (by internal) (fun x => ?_) (guaranteeI_spec E' α)
    constructor
    · rintro ⟨b, hb, hx⟩
      obtain ⟨β, hβ, rfl⟩ := (isBehavioral_iff hK).1 hb
      exact ⟨_, (isInnerProb_iff hK hE hα hβ).1 hx, β, hβ, rfl⟩
    · rintro ⟨_, rfl, β, hβ, rfl⟩
      exact ⟨_, (isBehavioral_iff hK).2 ⟨β, hβ, rfl⟩, (isInnerProb_iff hK hE hα hβ).2 rfl⟩
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨α, hα, rfl⟩ := (isBehavioral_iff hK).1 hx
    exact ⟨_, (key α hα a).1 h, α, hα, rfl⟩
  · rintro ⟨_, rfl, α, hα, rfl⟩
    exact ⟨_, (isBehavioral_iff hK).2 ⟨α, hα, rfl⟩, (key α hα _).2 rfl⟩

/-- **The upper value** exists, is unique, and is `upperV E`. -/
theorem isUpperValue_iff {v : M} :
    IsUpperValue K (C (Bool × Bool)) E v ↔ v = c (upperV R E') := by
  refine exists_isGlb_iff hK (P := fun a => ∃ β, IsBeh β ∧ a = guaranteeII E' β) (by internal)
    (fun a => ?_) (upperV_spec E')
  have key : ∀ β : IFun M (Str M (Bool × Bool) × Bool) R, IsBeh β → ∀ a,
      (∃ B, (∀ x, x ε B ↔ ∃ α, IsBehavioral K (C (Bool × Bool)) α ∧
        IsOuterProb K (C (Bool × Bool)) α (c (curry β)) E x) ∧ IsLub K B a) ↔
        a = c (guaranteeII E' β) := fun β hβ a => by
    refine exists_isLub_iff hK
      (P := fun x => ∃ α, IsBeh α ∧ x = 1 - iw (pairKer α β) (compl E') Str.nil)
      (by internal) (fun x => ?_) (guaranteeII_spec E' β)
    constructor
    · rintro ⟨b, hb, hx⟩
      obtain ⟨α, hα, rfl⟩ := (isBehavioral_iff hK).1 hb
      exact ⟨_, (isOuterProb_iff hK hE hα hβ).1 hx, α, hα, rfl⟩
    · rintro ⟨_, rfl, α, hα, rfl⟩
      exact ⟨_, (isBehavioral_iff hK).2 ⟨α, hα, rfl⟩, (isOuterProb_iff hK hE hα hβ).2 rfl⟩
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨β, hβ, rfl⟩ := (isBehavioral_iff hK).1 hx
    exact ⟨_, (key β hβ a).1 h, β, hβ, rfl⟩
  · rintro ⟨_, rfl, β, hβ, rfl⟩
    exact ⟨_, (isBehavioral_iff hK).2 ⟨β, hβ, rfl⟩, (key β hβ _).2 rfl⟩

omit hK hE

/-- The lower value is at most the upper value. -/
theorem lowerV_le_upperV (E : SeqSet M (Bool × Bool)) : lowerV R E ≤ upperV R E := by
  refine (lowerV_spec E).2 ?_
  rintro _ ⟨α, hα, rfl⟩
  refine (upperV_spec E).2 ?_
  rintro _ ⟨β, hβ, rfl⟩
  have h₁ := (guaranteeI_spec E α).1 ⟨β, hβ, rfl⟩
  have h₂ := (guaranteeII_spec E β).1 ⟨α, hα, rfl⟩
  have h₃ := iw_add_le_one (pairKer_isKer hα hβ) (A := E) (B := compl E) Str.nil
    fun z hz => hz.2 hz.1
  linarith

include hK

/-- **The axiom.** `BlackwellIn K` says that the lower value and the upper value of every game
agree. -/
theorem blackwellIn_iff :
    BlackwellIn K ↔ ∀ E : SeqSet M (Bool × Bool), lowerV R E = upperV R E := by
  constructor
  · intro h E
    obtain ⟨S, hS⟩ := exists_codeSet E
    obtain ⟨v, h₁, h₂⟩ := h (C (Bool × Bool)) S (isMoves_iff.2 rfl) fun p hp => by
      obtain ⟨z, rfl, -⟩ := (hS p).1 hp
      exact isPlay_iff_code.2 ⟨z, rfl⟩
    exact code_eq_iff.1 (((isLowerValue_iff hK hS).1 h₁).symm.trans ((isUpperValue_iff hK hS).1 h₂))
  · intro h Z E hZ hE
    obtain rfl := isMoves_iff.1 hZ
    have hE' := exists_codes hE
    exact ⟨_, (isLowerValue_iff hK hE').2 rfl, (isUpperValue_iff hK hE').2 (by rw [h])⟩

/-- Binary Blackwell determinacy in the form in which it is used. -/
theorem interface_of_blackwellIn (h : BlackwellIn K) : Interface M R := by
  intro E
  refine ⟨lowerV R E, fun r hr => ⟨?_, ?_⟩⟩
  · by_contra hn
    have : lowerV R E ≤ lowerV R E - r := (lowerV_spec E).2 (by
      rintro _ ⟨α, hα, rfl⟩
      by_contra h'
      push Not at h'
      exact hn ⟨α, hα, fun β hβ => h'.trans_le ((guaranteeI_spec E α).1 ⟨β, hβ, rfl⟩)⟩)
    linarith
  · by_contra hn
    have : lowerV R E + r ≤ upperV R E := (upperV_spec E).2 (by
      rintro _ ⟨β, hβ, rfl⟩
      by_contra h'
      push Not at h'
      refine hn ⟨β, hβ, fun α hα => ?_⟩
      have := (guaranteeII_spec E β).1 ⟨α, hα, rfl⟩
      linarith)
    linarith [(blackwellIn_iff hK).1 h E]

end Blackwell
