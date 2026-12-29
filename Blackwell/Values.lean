import Blackwell.FieldAxioms
import Blackwell.InnerWeight

/-!
# Strategies, weights and finite sums, evaluated

Let `K` be a complete ordered field of a model `M` of ZF, and let `R` be the type of its elements.
The notions of `Blackwell.BlackwellGames` are compared with the coded types used in the proofs. Here
this is done for bits, finite sequences, least upper bounds, behavioral strategies
(`isBehavioral_iff`), the weight function of a pair of strategies (`isPairWeight_iff`), and finite
sums (`isFinSum_iff`). In particular the weight function and the sums exist and are unique.
`Blackwell.GameValues` treats closed sets and the values of games.
-/

universe u v

namespace Blackwell

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Blackwell.ToFoundation

set_option linter.unusedSectionVars false

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "c" => ICode.code (V := M)
local notation "C" => ICode.carrier (V := M)

/-! ### Bits, moves and finite sequences -/

lemma code_false_eq : c false = (∅ : M) := code_bfalse

lemma code_true_eq : c true = (succ ∅ : M) := by
  rw [code_btrue]
  exact mem_ext_iff.2 fun x => by simp [one_def', mem_succ_iff]

lemma isTwo_iff {t : M} : IsTwo t ↔ t = C Bool := by
  have h : (C Bool : M) = {∅, succ ∅} := by
    refine mem_ext_iff.2 fun x => ?_
    rw [ICode.mem_carrier]
    simp only [Bool.exists_bool, code_false_eq, code_true_eq, mem_insert, mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  simp [IsTwo, isEmp_iff, isSucc_iff, isUPair_iff, h]

lemma isMoves_iff {Z : M} : IsMoves Z ↔ Z = C (Bool × Bool) := by
  simp only [IsMoves, isTwo_iff, isProd_iff, exists_eq_left]; rfl

section
variable {X : Type v} [ICode M X]

lemma mem_carrier_iff {x : M} : x ε C X ↔ ∃ a : X, x = c a :=
  (ICode.mem_carrier (α := X) x).trans (exists_congr fun _ => eq_comm)

lemma code_mem' (a : X) : c a ε C X := mem_iff_mem.2 (code_mem a)

lemma exists_code' {x : M} (h : x ε C X) : ∃ a : X, c a = x := exists_code (mem_iff_mem.1 h)

lemma isSnoc_iff {t : M} {h : Str M X} {x : X} : IsSnoc t (c h) (c x) ↔ t = c (h ⌢ x) := by
  rw [mem_ext_iff, Str.code_snoc]
  constructor
  · rintro ⟨n, Y, p, hn, hp, ht⟩ q
    rw [isFunc_iff] at hn
    rw [isOPair_iff.1 hp, ← domain_eq_of_mem_function hn] at ht
    rw [mem_insert, or_comm]; exact ht q
  · intro ht
    refine ⟨domain (c h), C X, ⟨domain (c h), c x⟩ₖ, isFunc_iff.2 h.mem_function, isOPair_iff.2 rfl,
      fun q => ?_⟩
    rw [mem_iff_mem, ht, mem_insert, or_comm]; exact Iff.rfl

/-- The functions of `M` from a natural number to a set of codes are the finite sequences. -/
lemma isFunc_str {s : M} {n : N M} : IsFunc s (c n) (C X) ↔ ∃ t : Str M X, t.len = n ∧ c t = s := by
  rw [isFunc_iff]
  constructor
  · intro h
    exact ⟨⟨s, mem_finSeq_iff.2 ⟨c n, n.2, h⟩⟩, Subtype.ext (domain_eq_of_mem_function h), rfl⟩
  · rintro ⟨t, rfl, rfl⟩; exact t.mem_function

/-- Entries of a finite sequence. -/
lemma app_str [Inhabited X] {t : Str M X} {x y : M} :
    App (c t) x y ↔ ∃ i < t.len, x = c i ∧ y = c (pad t i) := by
  have h := code_res (pad t) t.len
  rw [res_pad] at h
  rw [app_iff, h, kpair_mem_restrict_iff, ← app_iff, app_code_iff]
  constructor
  · rintro ⟨⟨i, rfl, rfl⟩, hi⟩; exact ⟨i, N.code_mem_code.1 hi, rfl, rfl⟩
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨i, rfl, rfl⟩, N.code_mem_code.2 hi⟩

end

/-- The elements of a natural number are the smaller natural numbers. -/
lemma exists_lt_of_mem {n : N M} {x : M} (hx : x ε c n) : ∃ i < n, x = c i := by
  obtain ⟨y, hy, -⟩ := (isFunc_str.2 ⟨res (⟨fun _ => false, by internal⟩ : Seq M Bool) n,
    len_res _ _, rfl⟩).2 x hx
  obtain ⟨i, hi, hi', -⟩ := app_str.1 hy
  exact ⟨i, by rwa [len_res] at hi, hi'⟩

/-- A set `S` of `M` consists of the codes of the elements with the property `P`. -/
def Codes {X : Type v} [ICode M X] (S : M) (P : X → Prop) : Prop := ∀ x, x ε S ↔ ∃ a, x = c a ∧ P a

/-! ### Bounds of sets of numbers -/

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [ICode M R] [IReal M R]
variable {K : FieldData M} (hK : Represents K R)
include hK

lemma Represents.mem_iff {x : M} : x ε K.R ↔ ∃ a : R, x = c a := by
  rw [hK.carrier]; exact mem_carrier_iff

lemma isLub_iff {B : M} {P : R → Prop} (hB : Codes B P) {s : R} (hs : IsLUB {a | P a} s) {r : M} :
    IsLub K B r ↔ r = c s := by
  constructor
  · rintro ⟨hr, h₁, h₂⟩
    obtain ⟨r, rfl⟩ := hK.mem_iff.1 hr
    congr 1
    refine le_antisymm ((hK.le r s).1 (h₂ _ (hK.mem_iff.2 ⟨s, rfl⟩) fun x hx => ?_))
      (hs.2 fun a ha => (hK.le a r).1 (h₁ _ ((hB _).2 ⟨a, rfl, ha⟩)))
    obtain ⟨a, rfl, ha⟩ := (hB x).1 hx
    exact (hK.le a s).2 (hs.1 ha)
  · rintro rfl
    refine ⟨hK.mem_iff.2 ⟨s, rfl⟩, fun x hx => ?_, fun b hb h => ?_⟩
    · obtain ⟨a, rfl, ha⟩ := (hB x).1 hx
      exact (hK.le a s).2 (hs.1 ha)
    · obtain ⟨b, rfl⟩ := hK.mem_iff.1 hb
      exact (hK.le s b).2 (hs.2 fun a ha => (hK.le a b).1 (h _ ((hB _).2 ⟨a, rfl, ha⟩)))

lemma isGlb_iff {B : M} {P : R → Prop} (hB : Codes B P) {s : R} (hs : IsGLB {a | P a} s) {r : M} :
    IsGlb K B r ↔ r = c s := by
  constructor
  · rintro ⟨hr, h₁, h₂⟩
    obtain ⟨r, rfl⟩ := hK.mem_iff.1 hr
    congr 1
    refine le_antisymm (hs.2 fun a ha => (hK.le r a).1 (h₁ _ ((hB _).2 ⟨a, rfl, ha⟩)))
      ((hK.le s r).1 (h₂ _ (hK.mem_iff.2 ⟨s, rfl⟩) fun x hx => ?_))
    obtain ⟨a, rfl, ha⟩ := (hB x).1 hx
    exact (hK.le s a).2 (hs.1 ha)
  · rintro rfl
    refine ⟨hK.mem_iff.2 ⟨s, rfl⟩, fun x hx => ?_, fun b hb h => ?_⟩
    · obtain ⟨a, rfl, ha⟩ := (hB x).1 hx
      exact (hK.le s a).2 (hs.1 ha)
    · obtain ⟨b, rfl⟩ := hK.mem_iff.1 hb
      exact (hK.le b s).2 (hs.2 fun a ha => (hK.le b a).1 (h _ ((hB _).2 ⟨a, rfl, ha⟩)))

/-- The least upper bound of a set of numbers given by a condition `Q` on elements of `M`. -/
lemma exists_isLub_iff {Q : M → Prop} {P : R → Prop} (hP : Internal M P)
    (hQ : ∀ x, Q x ↔ ∃ a, x = c a ∧ P a) {s : R} (hs : IsLUB {a | P a} s) {r : M} :
    (∃ B, (∀ x, x ε B ↔ Q x) ∧ IsLub K B r) ↔ r = c s := by
  constructor
  · rintro ⟨B, hB, h⟩
    exact (isLub_iff hK (fun x => (hB x).trans (hQ x)) hs).1 h
  · intro h
    obtain ⟨B, hB⟩ := exists_codeSet (⟨P, hP⟩ : IFun M R Prop)
    exact ⟨B, fun x => (hB x).trans (hQ x).symm, (isLub_iff hK hB hs).2 h⟩

lemma exists_isGlb_iff {Q : M → Prop} {P : R → Prop} (hP : Internal M P)
    (hQ : ∀ x, Q x ↔ ∃ a, x = c a ∧ P a) {s : R} (hs : IsGLB {a | P a} s) {r : M} :
    (∃ B, (∀ x, x ε B ↔ Q x) ∧ IsGlb K B r) ↔ r = c s := by
  constructor
  · rintro ⟨B, hB, h⟩
    exact (isGlb_iff hK (fun x => (hB x).trans (hQ x)) hs).1 h
  · intro h
    obtain ⟨B, hB⟩ := exists_codeSet (⟨P, hP⟩ : IFun M R Prop)
    exact ⟨B, fun x => (hB x).trans (hQ x).symm, (isGlb_iff hK hB hs).2 h⟩

/-! ### Strategies -/

lemma isDist_iff {p : M} : IsDist K p ↔ ∃ q : IFun M Bool R, p = c q ∧
    (0 ≤ q false ∧ 0 ≤ q true) ∧ q false + q true = 1 := by
  constructor
  · rintro ⟨t, z, o, x, y, hz, ho, ht, hp, hx, hy, hxy, h₁, -, h₂, -⟩
    obtain rfl := isEmp_iff.1 hz
    obtain rfl := isSucc_iff.1 ho
    obtain rfl := isTwo_iff.1 ⟨_, _, hz, ho, ht⟩
    rw [hK.carrier] at hp
    obtain ⟨q, rfl⟩ := isFunc_iff_code.1 hp
    rw [← code_false_eq, app_code_iff] at hx
    rw [← code_true_eq, app_code_iff] at hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain rfl := (code_eq_iff.1 ha).symm
    obtain rfl := (code_eq_iff.1 hb).symm
    rw [hK.one] at hxy
    rw [hK.zero] at h₁ h₂
    exact ⟨q, rfl, ⟨(hK.le _ _).1 h₁, (hK.le _ _).1 h₂⟩, (hK.add _ _ _).1 hxy⟩
  · rintro ⟨q, rfl, ⟨h₁, h₂⟩, h₃⟩
    refine ⟨C Bool, ∅, succ ∅, c (q false), c (q true), isEmp_iff.2 rfl, isSucc_iff.2 rfl, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨z, o, hz, ho, ht⟩ := isTwo_iff.2 (rfl : (C Bool : M) = _)
      obtain rfl := isEmp_iff.1 hz
      obtain rfl := isSucc_iff.1 ho
      exact ht
    · rw [hK.carrier]; exact isFunc_code q
    · rw [← code_false_eq]; exact app_code.2 rfl
    · rw [← code_true_eq]; exact app_code.2 rfl
    · rw [hK.one]; exact (hK.add _ _ _).2 h₃
    · rw [hK.zero]; exact (hK.le _ _).2 h₁
    · rw [hK.one]; exact (hK.le _ _).2 (by linarith)
    · rw [hK.zero]; exact (hK.le _ _).2 h₂
    · rw [hK.one]; exact (hK.le _ _).2 (by linarith)

omit hK in
/-- A strategy as a function that assigns to each history a function on the two bits. -/
noncomputable def curry (α : IFun M (Str M (Bool × Bool) × Bool) R) :
    IFun M (Str M (Bool × Bool)) (IFun M Bool R) :=
  ⟨fun h => ⟨fun a => α (h, a), by internal⟩, by internal⟩

/-- The behavioral strategies of `M` are the codes of the internal ones. -/
lemma isBehavioral_iff {a : M} : IsBehavioral K (C (Bool × Bool)) a ↔
    ∃ α : IFun M (Str M (Bool × Bool) × Bool) R, IsBeh α ∧ a = c (curry α) := by
  constructor
  · rintro ⟨S, D, hS, hD, ha⟩
    obtain rfl := isFinSeqs_iff.1 hS
    have hD' : D ⊆ C (IFun M Bool R) := fun p hp => by
      obtain ⟨q, rfl, -⟩ := (isDist_iff hK).1 ((hD p).1 hp)
      exact code_mem q
    obtain ⟨F, rfl⟩ := isFunc_iff_code.1 (isFunc_iff.2
      (mem_function_of_mem_function_of_subset (isFunc_iff.1 ha) hD') :
      IsFunc a (C (Str M (Bool × Bool))) (C (IFun M Bool R)))
    have hF : ∀ h, (0 ≤ F h false ∧ 0 ≤ F h true) ∧ F h false + F h true = 1 := fun h => by
      obtain ⟨x, y, -, hy, hxy⟩ := ha.1 ⟨c h, c (F h)⟩ₖ
        (mem_iff_mem.2 (mem_code_ifun.2 rfl))
      obtain ⟨-, rfl⟩ := kpair_iff.1 (isOPair_iff.1 hxy)
      obtain ⟨q, hq, h'⟩ := (isDist_iff hK).1 ((hD _).1 hy)
      rwa [code_eq_iff.1 hq]
    refine ⟨⟨fun p => F p.1 p.2, by internal⟩, ⟨fun h b => ?_, fun h => (hF h).2⟩, rfl⟩
    cases b
    · exact (hF h).1.1
    · exact (hF h).1.2
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨D, hD⟩ := exists_codeSet (⟨fun q => (0 ≤ q false ∧ 0 ≤ q true) ∧ q false + q true = 1,
      by internal⟩ : IFun M (IFun M Bool R) Prop)
    refine ⟨finSeq (C (Bool × Bool)), D, isFinSeqs_iff.2 rfl,
      fun p => (hD p).trans (isDist_iff hK).symm, ?_, fun x hx => ?_⟩
    · intro p hp
      obtain ⟨x, y, hx, -, hxy⟩ := (isFunc_code (curry α)).1 p hp
      obtain ⟨h, rfl, rfl⟩ := app_code_iff.1 ⟨p, hxy, hp⟩
      exact ⟨_, _, hx, (hD _).2 ⟨_, rfl, ⟨hα.nonneg h false, hα.nonneg h true⟩, hα.sum_one h⟩, hxy⟩
    · exact (isFunc_code (curry α)).2 x hx

omit hK in
lemma bitProb_iff {α : IFun M (Str M (Bool × Bool) × Bool) R} {h : Str M (Bool × Bool)} {a : Bool}
    {x : M} : BitProb (c (curry α)) (c h) (c a) x ↔ x = c (α (h, a)) := by
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨h', e, rfl⟩ := app_code_iff.1 hp
    obtain ⟨a', e', rfl⟩ := app_code_iff.1 hx
    rw [code_eq_iff.1 e, code_eq_iff.1 e']; rfl
  · rintro rfl
    exact ⟨_, app_code.2 rfl, app_code.2 rfl⟩

/-- The weight function of a pair of strategies exists, is unique, and is the product of the
transition probabilities. -/
theorem isPairWeight_iff {α β : IFun M (Str M (Bool × Bool) × Bool) R} {w : M} :
    IsPairWeight K (C (Bool × Bool)) (c (curry α)) (c (curry β)) w ↔
      w = c (⟨fun s => wt (pairKer α β) s, by internal⟩ : IFun M (Str M (Bool × Bool)) R) := by
  constructor
  · rintro ⟨S, hS, hw, h₀, h₁⟩
    obtain rfl := isFinSeqs_iff.1 hS
    rw [hK.carrier] at hw
    obtain ⟨W, rfl⟩ := isFunc_iff_code.1 (show IsFunc w (C (Str M (Bool × Bool))) (C R) from hw)
    congr 1
    ext s
    induction s using Str.ind with
    | hP => internal
    | nil =>
      have := h₀ ∅ (isEmp_iff.2 rfl)
      rw [hK.one, ← Str.code_nil (V := M) (α := Bool × Bool)] at this
      change W Str.nil = wt (pairKer α β) Str.nil
      rw [wt_nil, ← app_code.1 this]
    | snoc s x ih =>
      obtain ⟨a, b⟩ := x
      have := h₁ (c s) (c (a, b)) (c (s ⌢ (a, b))) (c a) (c b) _ _ _ _ _ (code_mem' s)
        (code_mem' (a, b)) (isOPair_iff.2 rfl) (isSnoc_iff.2 rfl) (bitProb_iff.2 rfl)
        (bitProb_iff.2 rfl) (app_code.2 rfl) ((hK.mul _ _ _).2 rfl) ((hK.mul _ _ _).2 rfl)
      change W s = wt (pairKer α β) s at ih
      change W (s ⌢ (a, b)) = wt (pairKer α β) (s ⌢ (a, b))
      rw [← app_code.1 this, ih, wt_snoc, pairKer_apply, mul_assoc]
  · rintro rfl
    refine ⟨finSeq (C (Bool × Bool)), isFinSeqs_iff.2 rfl, by rw [hK.carrier]; exact isFunc_code _,
      fun e he => ?_, fun h y h' a b x₁ x₂ u v q hh hy hab hh' ha hb hu hq hv => ?_⟩
    · rw [isEmp_iff.1 he, hK.one, ← Str.code_nil (V := M) (α := Bool × Bool), app_code,
        IFun.coe_mk, wt_nil]
    · obtain ⟨h, rfl⟩ := exists_code' (X := Str M (Bool × Bool)) hh
      obtain ⟨⟨a', b'⟩, rfl⟩ := exists_code' (X := Bool × Bool) hy
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 ((code_pair a' b').symm.trans (isOPair_iff.1 hab))
      obtain rfl := isSnoc_iff.1 hh'
      obtain rfl := bitProb_iff.1 ha
      obtain rfl := bitProb_iff.1 hb
      obtain ⟨h₁, e, rfl⟩ := app_code_iff.1 hu
      obtain rfl := (code_eq_iff.1 e).symm
      obtain ⟨-, -, hq'⟩ := isOp_mem hK.op_mul hq
      obtain ⟨q, rfl⟩ := hK.mem_iff.1 hq'
      obtain ⟨-, -, hv'⟩ := isOp_mem hK.op_mul hv
      obtain ⟨v, rfl⟩ := hK.mem_iff.1 hv'
      rw [app_code, IFun.coe_mk, wt_snoc, pairKer_apply, ← (hK.mul _ _ _).1 hv,
        ← (hK.mul _ _ _).1 hq, IFun.coe_mk, mul_assoc]

/-! ### Finite sums -/

/-- **Finite sums.** For a set `D` of sequences of one length `m`, the sum in the sense of
`IsFinSum` exists, is unique, and is the sum over the level. -/
theorem isFinSum_iff {X : Type} [ICode M X] [Fintype X] {g : IFun M (Str M X) R}
    {T : IFun M (Str M X) Prop} {m : N M} {D r : M}
    (hD : Codes D fun s : Str M X => T s ∧ s.len = m) :
    IsFinSum K (c g) D r ↔ r = c (levelSum g T m) := by
  constructor
  · rintro ⟨w, n, n', e, s, hw, hn, hn', he, hs, ⟨z, hz, h₀⟩, h₁, hr⟩
    obtain rfl := isOmega_iff.1 hw
    obtain ⟨n, rfl⟩ := exists_code' (X := N M) hn
    obtain rfl : n' = c (n + 1) := by rw [isSucc_iff.1 hn', ← N.succ_eq]; rfl
    have hDs : D ⊆ C (Str M X) := fun x hx => by
      obtain ⟨t, rfl, -⟩ := (hD x).1 hx; exact code_mem t
    obtain ⟨E, hE, rfl⟩ := isFunc_str.1 (isFunc_iff.2
      (mem_function_of_mem_function_of_subset (isFunc_iff.1 he.1) hDs) :
      IsFunc e (c n) (C (Str M X)))
    rw [hK.carrier] at hs
    obtain ⟨S, hS, rfl⟩ := isFunc_str.1 hs
    have hE' : ∀ i < n, App (c E) (c i) (c (pad E i)) := fun i hi =>
      app_str.2 ⟨i, by rwa [hE], rfl, rfl⟩
    have hmem : ∀ i < n, T (pad E i) ∧ (pad E i).len = m := fun i hi => by
      obtain ⟨p, hp, hp'⟩ := hE' i hi
      obtain ⟨x, y, -, hy, hxy⟩ := he.1.1 p hp'
      rw [isOPair_iff.1 hp] at hxy
      obtain ⟨-, rfl⟩ := kpair_iff.1 (isOPair_iff.1 hxy)
      obtain ⟨t, ht, h⟩ := (hD _).1 hy
      rwa [code_eq_iff.1 ht]
    have henum : IsEnum T m n (pad E) := by
      refine ⟨hmem, fun t ht hl => ?_, fun i hi j hj hij => ?_⟩
      · obtain ⟨x, ⟨hx, hx'⟩, -⟩ := he.2 (c t) ((hD _).2 ⟨t, rfl, ht, hl⟩)
        obtain ⟨i, hi, -, hi'⟩ := app_str.1 hx'
        exact ⟨i, by rwa [hE] at hi, (code_eq_iff.1 hi').symm⟩
      · obtain ⟨x, -, hu⟩ := he.2 (c (pad E i)) ((hD _).2 ⟨_, rfl, hmem i hi⟩)
        have a₁ := hu (c i) ⟨N.code_mem_code.2 hi, hE' i hi⟩
        have a₂ := hu (c j) ⟨N.code_mem_code.2 hj, by rw [hij]; exact hE' j hj⟩
        exact code_eq_iff.1 (a₁.trans a₂.symm)
    have hS₀ : pad S 0 = 0 := by
      rw [isEmp_iff.1 hz, ← N.code_zero, hK.zero] at h₀
      obtain ⟨i, -, hi, hi'⟩ := app_str.1 h₀
      rw [code_eq_iff.1 hi, ← code_eq_iff.1 hi']
    have hS₁ : ∀ i < n, pad S (i + 1) = pad S i + g (pad E i) := fun i hi => by
      obtain ⟨i', d, a, b, y, hi', hd, ha, hb, hy, hy'⟩ := h₁ (c i) (N.code_mem_code.2 hi)
      obtain rfl : i' = c (i + 1) := by rw [isSucc_iff.1 hi', ← N.succ_eq]; rfl
      obtain ⟨j, -, e₁, rfl⟩ := app_str.1 hd
      obtain ⟨t, e₂, rfl⟩ := app_code_iff.1 ha
      obtain ⟨k, -, e₃, rfl⟩ := app_str.1 hb
      obtain ⟨l, -, e₄, rfl⟩ := app_str.1 hy'
      rw [← code_eq_iff.1 e₁] at e₂
      rw [code_eq_iff.1 e₂, code_eq_iff.1 e₄, code_eq_iff.1 e₃]
      exact ((hK.add _ _ _).1 hy).symm
    obtain ⟨i, -, hi, rfl⟩ := app_str.1 hr
    rw [← code_eq_iff.1 hi, levelSum_of_enum henum hS₀ hS₁]
  · rintro rfl
    obtain ⟨n, e, he⟩ := exists_enum m T
    let s : IFun M (N M) R :=
      ⟨fun i => nrec 0 ⟨fun p => p.2 + g (e p.1), by internal⟩ i, by internal⟩
    have s₀ : s 0 = 0 := nrec_zero
    have s₁ : ∀ i, s (i + 1) = s i + g (e i) := fun i => by
      simp only [s, IFun.coe_mk]; rw [← N.succ_eq, nrec_succ]; rfl
    have hsum := levelSum_of_enum he s₀ fun i _ => s₁ i
    have app_e : ∀ {x y : M}, App (c (res e n)) x y ↔ ∃ i < n, x = c i ∧ y = c (e i) := by
      intro x y
      rw [app_str, len_res]
      exact exists_congr fun i => and_congr_right fun hi => by rw [pad_res hi]
    have app_s : ∀ {x y : M}, App (c (res s (n + 1))) x y ↔ ∃ i < n + 1, x = c i ∧ y = c (s i) := by
      intro x y
      rw [app_str, len_res]
      exact exists_congr fun i => and_congr_right fun hi => by rw [pad_res hi]
    have hsucc : ∀ i : N M, IsSucc (c (i + 1)) (c i) := fun i =>
      isSucc_iff.2 (by rw [← N.succ_eq]; rfl)
    refine ⟨ω, c n, c (n + 1), c (res e n), c (res s (n + 1)), isOmega_iff.2 rfl, n.2, hsucc n,
      ⟨⟨fun p hp => ?_, fun x hx => ?_⟩, fun y hy => ?_⟩, ?_, ⟨∅, isEmp_iff.2 rfl, ?_⟩,
      fun x hx => ?_, ?_⟩
    · obtain ⟨x, y, hx, -, hxy⟩ := (isFunc_str.2 ⟨res e n, len_res e n, rfl⟩).1 p hp
      obtain ⟨i, hi, rfl, rfl⟩ := app_e.1 ⟨p, hxy, hp⟩
      exact ⟨_, _, hx, (hD _).2 ⟨_, rfl, he.mem i hi⟩, hxy⟩
    · exact (isFunc_str.2 ⟨res e n, len_res e n, rfl⟩).2 x hx
    · obtain ⟨t, rfl, ht, hl⟩ := (hD y).1 hy
      obtain ⟨i, hi, rfl⟩ := he.surj t ht hl
      refine ⟨c i, ⟨N.code_mem_code.2 hi, app_e.2 ⟨i, hi, rfl, rfl⟩⟩, ?_⟩
      rintro x ⟨-, hx⟩
      obtain ⟨j, hj, rfl, hj'⟩ := app_e.1 hx
      rw [he.inj i hi j hj (code_eq_iff.1 hj')]
    · rw [hK.carrier]; exact isFunc_str.2 ⟨_, len_res _ _, rfl⟩
    · rw [hK.zero, ← s₀, ← N.code_zero]
      exact app_s.2 ⟨0, lt_of_le_of_lt zero_le (N.lt_add_one' n), rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := exists_lt_of_mem hx
      exact ⟨c (i + 1), c (e i), c (g (e i)), c (s i), c (s i + g (e i)), hsucc i,
        app_e.2 ⟨i, hi, rfl, rfl⟩, app_code.2 rfl,
        app_s.2 ⟨i, hi.trans (N.lt_add_one' n), rfl, rfl⟩, (hK.add _ _ _).2 rfl,
        app_s.2 ⟨i + 1, by simpa using hi, rfl, by rw [s₁]⟩⟩
    · rw [← hsum]; exact app_s.2 ⟨n, N.lt_add_one' n, rfl, rfl⟩

end Blackwell
