import Blackwell.Dictionary
import Blackwell.RealField

/-!
# The axioms of a complete ordered field

`IsRealField K` is a list of axioms for sets of a model `M` of ZF. It is compared with Lean's
algebraic structures.

* `exists_represents`: if `IsRealField K`, then the elements of `K.R` form an ordered field in Lean,
  with the given operations and order, which is complete in the sense of `M`.
* `exists_realField`: in every model of ZF there is `K` with `IsRealField K`. So statements about
  all complete ordered fields of `M` are not vacuous.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Blackwell.ToFoundation

set_option linter.unusedSectionVars false

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "c" => ICode.code (V := M)

/-- The Lean type `R` is a copy of `K`: codes, operations and order agree. -/
structure Represents (K : FieldData M) (R : Type v) [Field R] [LinearOrder R] [ICode M R] :
    Prop where
  carrier : K.R = ICode.carrier (V := M) R
  op_add : IsOp K.add K.R
  op_mul : IsOp K.mul K.R
  add : ∀ x y z : R, App₂ K.add (c x) (c y) (c z) ↔ x + y = z
  mul : ∀ x y z : R, App₂ K.mul (c x) (c y) (c z) ↔ x * y = z
  le : ∀ x y : R, App K.le (c x) (c y) ↔ x ≤ y
  zero : K.zero = c (0 : R)
  one : K.one = c (1 : R)

/-! ### Binary operations -/

lemma isOp_iff {o X : M} : IsOp o X ↔ o ∈ X ^ (X ×ˢ X) := by
  simp [IsOp, isProd_iff, isFunc_iff]

lemma isOp_existsUnique {o X x y : M} (h : IsOp o X) (hx : x ε X) (hy : y ε X) :
    ∃! z, App₂ o x y z := by
  obtain ⟨z, hz, hu⟩ := exists_unique_of_mem_function (isOp_iff.1 h) ⟨x, y⟩ₖ
    (kpair_mem_iff.2 ⟨hx, hy⟩)
  exact ⟨z, app₂_iff.2 hz, fun w hw => hu w (app₂_iff.1 hw)⟩

lemma isOp_mem {o X x y z : M} (h : IsOp o X) (hz : App₂ o x y z) : x ε X ∧ y ε X ∧ z ε X := by
  obtain ⟨h₁, h₂⟩ := mem_of_mem_functions (isOp_iff.1 h) (app₂_iff.1 hz)
  obtain ⟨h₃, h₄⟩ := kpair_mem_iff.1 h₁
  exact ⟨h₃, h₄, h₂⟩

/-! ### From the axioms to a field in Lean -/

/-- The axioms of an ordered field give an ordered field on the type of elements of `K.R`. -/
theorem exists_field {K : FieldData M} (hK : IsField K) (hO : IsFieldOrder K) :
    ∃ (_ : Field (El K.R)) (_ : LinearOrder (El K.R)) (_ : IsStrictOrderedRing (El K.R)),
      Represents K (El K.R) := by
  classical
  obtain ⟨⟨hA, h0, ac, aa, a0⟩, ⟨hMu, h1, mc, ma, m1⟩, h01, hneg, hinv, hd⟩ := hK
  obtain ⟨tot, anti, tr, oadd, omul⟩ := hO
  let S := El K.R
  let ad : S → S → S := fun x y => ⟨(isOp_existsUnique hA x.2 y.2).choose,
    (isOp_mem hA (isOp_existsUnique hA x.2 y.2).choose_spec.1).2.2⟩
  let mu : S → S → S := fun x y => ⟨(isOp_existsUnique hMu x.2 y.2).choose,
    (isOp_mem hMu (isOp_existsUnique hMu x.2 y.2).choose_spec.1).2.2⟩
  have hadd : ∀ x y z : S, App₂ K.add x.1 y.1 z.1 ↔ ad x y = z := fun x y z => by
    have := (isOp_existsUnique hA x.2 y.2).choose_spec
    exact ⟨fun h => Subtype.ext (this.2 _ h).symm, fun h => h ▸ this.1⟩
  have hmul : ∀ x y z : S, App₂ K.mul x.1 y.1 z.1 ↔ mu x y = z := fun x y z => by
    have := (isOp_existsUnique hMu x.2 y.2).choose_spec
    exact ⟨fun h => Subtype.ext (this.2 _ h).symm, fun h => h ▸ this.1⟩
  have had : ∀ x y : S, App₂ K.add x.1 y.1 (ad x y).1 := fun x y => (hadd _ _ _).2 rfl
  have hmu : ∀ x y : S, App₂ K.mul x.1 y.1 (mu x y).1 := fun x y => (hmul _ _ _).2 rfl
  let z0 : S := ⟨K.zero, h0⟩
  let o1 : S := ⟨K.one, h1⟩
  have addc : ∀ x y, ad x y = ad y x := fun x y =>
    ((hadd y x (ad x y)).1 (ac _ _ _ x.2 y.2 (had x y))).symm
  have mulc : ∀ x y, mu x y = mu y x := fun x y =>
    ((hmul y x (mu x y)).1 (mc _ _ _ x.2 y.2 (hmu x y))).symm
  have adda : ∀ x y z, ad (ad x y) z = ad x (ad y z) := fun x y z =>
    ((hadd x (ad y z) (ad (ad x y) z)).1
      (aa _ _ _ _ _ _ x.2 y.2 z.2 (had x y) (had _ z) (had y z))).symm
  have mula : ∀ x y z, mu (mu x y) z = mu x (mu y z) := fun x y z =>
    ((hmul x (mu y z) (mu (mu x y) z)).1
      (ma _ _ _ _ _ _ x.2 y.2 z.2 (hmu x y) (hmu _ z) (hmu y z))).symm
  have add0 : ∀ x, ad x z0 = x := fun x => (hadd x z0 x).1 (a0 _ x.2)
  have mul1 : ∀ x, mu x o1 = x := fun x => (hmul x o1 x).1 (m1 _ x.2)
  have dist : ∀ x y z, mu x (ad y z) = ad (mu x y) (mu x z) := fun x y z =>
    ((hadd (mu x y) (mu x z) (mu x (ad y z))).1
      (hd _ _ _ _ _ _ _ x.2 y.2 z.2 (had y z) (hmu _ _) (hmu _ _) (hmu _ _))).symm
  have neg : ∀ x : S, ∃ y : S, ad x y = z0 := fun x => by
    obtain ⟨y, hy, h⟩ := hneg _ x.2
    exact ⟨⟨y, hy⟩, (hadd x ⟨y, hy⟩ z0).1 h⟩
  have inv : ∀ x : S, x ≠ z0 → ∃ y : S, mu x y = o1 := fun x hx => by
    obtain ⟨y, hy, h⟩ := hinv _ x.2 (fun h => hx (Subtype.ext h))
    exact ⟨⟨y, hy⟩, (hmul x ⟨y, hy⟩ o1).1 h⟩
  have mul0 : ∀ x, mu x z0 = z0 := fun x => by
    have e : ad (mu x z0) (mu x z0) = mu x z0 := by rw [← dist, add0]
    obtain ⟨y, hy⟩ := neg (mu x z0)
    have := adda (mu x z0) (mu x z0) y
    rw [e, hy, add0] at this; exact this.symm
  let r : CommRing S :=
    { add := ad, mul := mu, zero := z0, one := o1, neg := fun x => (neg x).choose
      add_assoc := adda, zero_add := fun x => (addc _ _).trans (add0 x), add_zero := add0
      add_comm := addc, mul_assoc := mula, mul_comm := mulc
      one_mul := fun x => (mulc _ _).trans (mul1 x), mul_one := mul1
      left_distrib := dist
      right_distrib := fun x y z => by
        change mu (ad x y) z = ad (mu x z) (mu y z)
        rw [mulc, dist, mulc z x, mulc z y]
      zero_mul := fun x => (mulc _ _).trans (mul0 x)
      mul_zero := mul0
      neg_add_cancel := fun x => (addc _ _).trans (neg x).choose_spec
      nsmul := @nsmulRec S ⟨z0⟩ ⟨ad⟩
      zsmul := @zsmulRec S ⟨z0⟩ ⟨ad⟩ ⟨fun x => (neg x).choose⟩ (@nsmulRec S ⟨z0⟩ ⟨ad⟩) }
  let F : Field S :=
    { r with
      inv := fun x => if h : x = z0 then z0 else (inv x h).choose
      exists_pair_ne := ⟨z0, o1, fun h => h01 (congrArg Subtype.val h)⟩
      mul_inv_cancel := fun x hx => by
        have e : (if h : x = z0 then z0 else (inv x h).choose) = (inv x hx).choose :=
          dite_eq_right hx
        exact (congrArg (mu x) e).trans (inv x hx).choose_spec
      inv_zero := by
        have e : (if h : z0 = z0 then z0 else (inv z0 h).choose) = z0 := dite_eq_left rfl
        exact e
      nnqsmul := _, nnqsmul_def := fun _ _ => rfl, qsmul := _, qsmul_def := fun _ _ => rfl }
  let O : LinearOrder S :=
    { le := fun x y => App K.le x.1 y.1
      le_refl := fun x => (tot _ _ x.2 x.2).elim id id
      le_trans := fun x y z => tr _ _ _ x.2 y.2 z.2
      le_antisymm := fun x y h h' => Subtype.ext (anti _ _ x.2 y.2 h h')
      le_total := fun x y => tot _ _ x.2 y.2
      toDecidableLE := Classical.decRel _ }
  have I : @IsOrderedRing S F.toSemiring O.toPartialOrder := by
    let _ := F
    let _ := O
    have key : ∀ x y z : S, x ≤ y → x + z ≤ y + z := fun x y z h =>
      oadd x.1 y.1 z.1 _ _ x.2 y.2 z.2 h (had x z) (had y z)
    have : IsOrderedAddMonoid S := by
      constructor <;> intro x y h z <;> first
        | exact key x y z h
        | (rw [add_comm z x, add_comm z y]; exact key x y z h)
    have mn : ∀ x y : S, 0 ≤ x → 0 ≤ y → 0 ≤ x * y := fun x y hx hy =>
      omul x.1 y.1 _ x.2 y.2 hx hy (hmu x y)
    have : ZeroLEOneClass S := ⟨by
      rcases le_total (0 : S) 1 with h | h
      · exact h
      · have h' : (0 : S) ≤ -1 := by simpa using key 1 0 (-1) h
        have := mn (-1) (-1) h' h'
        rwa [neg_mul_neg, one_mul] at this⟩
    exact IsOrderedRing.of_mul_nonneg fun x y hx hy => omul x.1 y.1 _ x.2 y.2 hx hy (hmu x y)
  refine ⟨F, O, ?_, rfl, hA, hMu, hadd, hmul, fun _ _ => Iff.rfl, rfl, rfl⟩
  let _ := F
  let _ := O
  have := I
  exact IsOrderedRing.toIsStrictOrderedRing S

/-- A complete ordered field of `M` is, as a Lean type, an ordered field that is complete in the
sense of `M`. -/
theorem exists_represents {K : FieldData M} (hK : IsRealField K) :
    ∃ (_ : Field (El K.R)) (_ : LinearOrder (El K.R)) (_ : IsStrictOrderedRing (El K.R)),
      Represents K (El K.R) ∧ IReal M (El K.R) := by
  obtain ⟨hF, hO, hsup⟩ := hK
  obtain ⟨F, O, I, hR⟩ := exists_field hF hO
  refine ⟨F, O, I, hR, ?_, ?_, ?_, ?_⟩
  · refine .of_definable (fun p z => ⟨p, z⟩ₖ ∈ K.add) (by definability) ?_
    rintro ⟨x, y⟩ z
    exact (app₂_iff.symm.trans (hR.add x y z)).trans eq_comm
  · refine .of_definable (fun p z => ⟨p, z⟩ₖ ∈ K.mul) (by definability) ?_
    rintro ⟨x, y⟩ z
    exact (app₂_iff.symm.trans (hR.mul x y z)).trans eq_comm
  · refine .prop_of_definable (fun p => p ∈ K.le) (by definability) ?_
    rintro ⟨x, y⟩
    exact app_iff.symm.trans (hR.le x y)
  · intro P hP ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨B, hB⟩ := exists_codeSet (⟨P, hP⟩ : IFun M (El K.R) Prop)
    obtain ⟨r, hr, hr₁, hr₂⟩ := hsup B
      (fun x hx => by obtain ⟨y, rfl, -⟩ := (hB x).1 hx; exact y.2) ⟨_, (hB _).2 ⟨a, rfl, ha⟩⟩
      ⟨b.1, b.2, fun x hx => by
        obtain ⟨y, rfl, hy⟩ := (hB x).1 hx
        exact (hR.le y b).2 (hb y hy)⟩
    refine ⟨⟨r, hr⟩, fun x hx => (hR.le x ⟨r, hr⟩).1 (hr₁ _ ((hB _).2 ⟨x, rfl, hx⟩)),
      fun x hx => (hR.le ⟨r, hr⟩ x).1 (hr₂ _ x.2 fun y hy => ?_)⟩
    obtain ⟨y, rfl, hy'⟩ := (hB y).1 hy
    exact (hR.le y x).2 (hx hy')

/-! ### Existence -/

/-- A complete ordered field in the sense of `M`, given as a Lean type, yields sets of `M` that
satisfy the axioms. -/
theorem exists_isRealField (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [ICode M R] [IReal M R] : ∃ K : FieldData M, IsRealField K := by
  let A : IFun M (R × R) R := ⟨fun p => p.1 + p.2, by internal⟩
  let B : IFun M (R × R) R := ⟨fun p => p.1 * p.2, by internal⟩
  obtain ⟨L, hL⟩ := exists_codeSet (⟨fun p => p.1 ≤ p.2, by internal⟩ : IFun M (R × R) Prop)
  let K : FieldData M := ⟨ICode.carrier (V := M) R, c A, c B, L, c (0 : R), c (1 : R)⟩
  have hAdd : ∀ {x y z : M}, App₂ K.add x y z ↔ ∃ a b : R, x = c a ∧ y = c b ∧ z = c (a + b) := by
    intro x y z
    rw [app₂_iff, ← app_iff, app_code_iff]
    constructor
    · rintro ⟨⟨a, b⟩, h, rfl⟩
      rw [code_pair, kpair_iff] at h
      exact ⟨a, b, h.1, h.2, rfl⟩
    · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨(a, b), rfl, rfl⟩
  have hMul : ∀ {x y z : M}, App₂ K.mul x y z ↔ ∃ a b : R, x = c a ∧ y = c b ∧ z = c (a * b) := by
    intro x y z
    rw [app₂_iff, ← app_iff, app_code_iff]
    constructor
    · rintro ⟨⟨a, b⟩, h, rfl⟩
      rw [code_pair, kpair_iff] at h
      exact ⟨a, b, h.1, h.2, rfl⟩
    · rintro ⟨a, b, rfl, rfl, rfl⟩; exact ⟨(a, b), rfl, rfl⟩
  have hLe : ∀ {x y : M}, App K.le x y ↔ ∃ a b : R, x = c a ∧ y = c b ∧ a ≤ b := by
    intro x y
    rw [app_iff, ← mem_iff_mem, hL]
    constructor
    · rintro ⟨⟨a, b⟩, h, h'⟩
      rw [code_pair, kpair_iff] at h
      exact ⟨a, b, h.1, h.2, h'⟩
    · rintro ⟨a, b, rfl, rfl, h⟩; exact ⟨(a, b), rfl, h⟩
  have hle : ∀ {a b : R}, App K.le (c a) (c b) ↔ a ≤ b := by
    intro a b
    rw [hLe]
    constructor
    · rintro ⟨a', b', h, h', h''⟩
      rwa [code_eq_iff.1 h, code_eq_iff.1 h']
    · exact fun h => ⟨a, b, rfl, rfl, h⟩
  have hadd : ∀ {a b d : R}, App₂ K.add (c a) (c b) (c d) ↔ a + b = d := by
    intro a b d
    rw [hAdd]
    constructor
    · rintro ⟨a', b', h, h', h''⟩
      rw [code_eq_iff.1 h, code_eq_iff.1 h', code_eq_iff.1 h'']
    · rintro rfl; exact ⟨a, b, rfl, rfl, rfl⟩
  have hmul : ∀ {a b d : R}, App₂ K.mul (c a) (c b) (c d) ↔ a * b = d := by
    intro a b d
    rw [hMul]
    constructor
    · rintro ⟨a', b', h, h', h''⟩
      rw [code_eq_iff.1 h, code_eq_iff.1 h', code_eq_iff.1 h'']
    · rintro rfl; exact ⟨a, b, rfl, rfl, rfl⟩
  have hR : ∀ {x : M}, x ε K.R → ∃ a : R, c a = x := fun h => exists_code h
  have mem : ∀ a : R, c a ε K.R := fun a => mem_iff_mem.2 (code_mem a)
  have opA : IsOp K.add K.R := isOp_iff.2 (code_mem A)
  have opB : IsOp K.mul K.R := isOp_iff.2 (code_mem B)
  refine ⟨K, ⟨⟨opA, mem 0, ?_, ?_, ?_⟩, ⟨opB, mem 1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro x y z - - h
    obtain ⟨a, b, rfl, rfl, rfl⟩ := hAdd.1 h
    exact hadd.2 (add_comm _ _)
  · rintro x y z a b d - - - h₁ h₂ h₃
    obtain ⟨x, y, rfl, rfl, rfl⟩ := hAdd.1 h₁
    obtain ⟨u, z, hu, rfl, rfl⟩ := hAdd.1 h₂
    obtain ⟨y', z', hy, hz, rfl⟩ := hAdd.1 h₃
    rw [← code_eq_iff.1 hu, ← code_eq_iff.1 hy, ← code_eq_iff.1 hz]
    exact hadd.2 (add_assoc _ _ _).symm
  · rintro x hx
    obtain ⟨x, rfl⟩ := hR hx
    exact hadd.2 (add_zero x)
  · rintro x y z - - h
    obtain ⟨a, b, rfl, rfl, rfl⟩ := hMul.1 h
    exact hmul.2 (mul_comm _ _)
  · rintro x y z a b d - - - h₁ h₂ h₃
    obtain ⟨x, y, rfl, rfl, rfl⟩ := hMul.1 h₁
    obtain ⟨u, z, hu, rfl, rfl⟩ := hMul.1 h₂
    obtain ⟨y', z', hy, hz, rfl⟩ := hMul.1 h₃
    rw [← code_eq_iff.1 hu, ← code_eq_iff.1 hy, ← code_eq_iff.1 hz]
    exact hmul.2 (mul_assoc _ _ _).symm
  · rintro x hx
    obtain ⟨x, rfl⟩ := hR hx
    exact hmul.2 (mul_one x)
  · exact fun h => zero_ne_one (α := R) (code_eq_iff.1 h)
  · rintro x hx
    obtain ⟨x, rfl⟩ := hR hx
    exact ⟨_, mem (-x), hadd.2 (add_neg_cancel x)⟩
  · rintro x hx hx₀
    obtain ⟨x, rfl⟩ := hR hx
    exact ⟨_, mem x⁻¹, hmul.2 (mul_inv_cancel₀ fun h => hx₀ (by rw [h]))⟩
  · rintro x y z s a b d - - - h₁ h₂ h₃ h₄
    obtain ⟨y, z, rfl, rfl, rfl⟩ := hAdd.1 h₁
    obtain ⟨x, s, rfl, hs, rfl⟩ := hMul.1 h₂
    obtain ⟨x', y', hx, hy, rfl⟩ := hMul.1 h₃
    obtain ⟨x'', z', hx', hz, rfl⟩ := hMul.1 h₄
    rw [← code_eq_iff.1 hs, ← code_eq_iff.1 hx, ← code_eq_iff.1 hy, ← code_eq_iff.1 hx',
      ← code_eq_iff.1 hz]
    exact hadd.2 (mul_add _ _ _).symm
  · rintro x y hx hy
    obtain ⟨x, rfl⟩ := hR hx
    obtain ⟨y, rfl⟩ := hR hy
    exact (le_total x y).imp hle.2 hle.2
  · rintro x y hx hy h₁ h₂
    obtain ⟨x, rfl⟩ := hR hx
    obtain ⟨y, rfl⟩ := hR hy
    rw [le_antisymm (hle.1 h₁) (hle.1 h₂)]
  · rintro x y z hx hy hz h₁ h₂
    obtain ⟨x, rfl⟩ := hR hx
    obtain ⟨y, rfl⟩ := hR hy
    obtain ⟨z, rfl⟩ := hR hz
    exact hle.2 ((hle.1 h₁).trans (hle.1 h₂))
  · rintro x y z a b - - - h₁ h₂ h₃
    obtain ⟨x, z, rfl, rfl, rfl⟩ := hAdd.1 h₂
    obtain ⟨y, z', rfl, hz, rfl⟩ := hAdd.1 h₃
    rw [← code_eq_iff.1 hz]
    exact hle.2 (by linarith [hle.1 h₁])
  · rintro x y a - - h₁ h₂ h₃
    obtain ⟨x, y, rfl, rfl, rfl⟩ := hMul.1 h₃
    exact hle.2 (mul_nonneg (hle.1 h₁) (hle.1 h₂))
  · rintro S hS ⟨x, hx⟩ ⟨b, hb, hb'⟩
    obtain ⟨b, rfl⟩ := hR hb
    obtain ⟨x, rfl⟩ := hR (hS _ hx)
    obtain ⟨s, hs⟩ := IReal.exists_lub (V := M) (fun x : R => c x ∈ S) (memSet R S).internal
      ⟨x, hx⟩ ⟨b, fun y hy => hle.1 (hb' _ hy)⟩
    refine ⟨c s, mem s, fun y hy => ?_, fun y hy hy' => ?_⟩
    · obtain ⟨y, rfl⟩ := hR (hS _ hy)
      exact hle.2 (hs.1 hy)
    · obtain ⟨y, rfl⟩ := hR hy
      exact hle.2 (hs.2 fun z hz => hle.1 (hy' _ hz))

/-- **Existence of the real numbers.** Every model of ZF contains a complete ordered field. -/
theorem exists_realField : ∃ K : FieldData M, IsRealField K := by
  obtain ⟨R, _, _, _, _, _⟩ := exists_ireal M
  exact exists_isRealField R

end Blackwell
