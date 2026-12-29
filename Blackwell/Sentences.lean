import Blackwell.Statement

/-!
# The main statement as a first-order sentence

Each notion of `Blackwell.Internal` and `Blackwell.BlackwellGames` is written here as an actual
formula of set theory, and a `realize_…` lemma proves that the formula means the readable definition
in every structure. So binary Blackwell determinacy and the axiom of determinacy are first-order
sentences, and one can ask whether ZF derives the implication between them.
-/

open FirstOrder Language

universe u

namespace Blackwell

/-- Universal quantification, naming the new variable. -/
def fAll {n : ℕ} (f : Fin (n + 1) → Fml (n + 1)) : Fml n := (f (Fin.last n)).all
/-- Existential quantification, naming the new variable. -/
def fEx {n : ℕ} (f : Fin (n + 1) → Fml (n + 1)) : Fml n := (f (Fin.last n)).ex

variable {M : Type u} [setLang.Structure M] {n : ℕ} (v : Empty → M) (xs : Fin n → M)

@[simp] lemma realize_fAll (f : Fin (n + 1) → Fml (n + 1)) :
    (fAll f).Realize v xs ↔ ∀ x : M, (f (Fin.last n)).Realize v (Fin.snoc xs x) := by
  simp [fAll]
@[simp] lemma realize_fEx (f : Fin (n + 1) → Fml (n + 1)) :
    (fEx f).Realize v xs ↔ ∃ x : M, (f (Fin.last n)).Realize v (Fin.snoc xs x) := by
  simp [fEx]

/-- The formula expressing `Sub`. -/
def fSub {n : ℕ} (a b : Fin n) : Fml n :=
  fAll fun x => fMem x a⁺ ⟹ fMem x b⁺
@[simp] lemma realize_fSub (a b : Fin n) :
    (fSub a b).Realize v xs ↔ Sub (xs a) (xs b) := by
  simp [fSub, Sub]

/-- The formula expressing `IsEmp`. -/
def fIsEmp {n : ℕ} (e : Fin n) : Fml n :=
  fAll fun x => ∼(fMem x e⁺)
@[simp] lemma realize_fIsEmp (e : Fin n) :
    (fIsEmp e).Realize v xs ↔ IsEmp (xs e) := by
  simp [fIsEmp, IsEmp]

/-- The formula expressing `IsSucc`. -/
def fIsSucc {n : ℕ} (s k : Fin n) : Fml n :=
  fAll fun x => fMem x s⁺ ⇔ (fMem x k⁺ ⊔ fEq x k⁺)
@[simp] lemma realize_fIsSucc (s k : Fin n) :
    (fIsSucc s k).Realize v xs ↔ IsSucc (xs s) (xs k) := by
  simp [fIsSucc, IsSucc]

/-- The formula expressing `IsUPair`. -/
def fIsUPair {n : ℕ} (c a b : Fin n) : Fml n :=
  fAll fun x => fMem x c⁺ ⇔ (fEq x a⁺ ⊔ fEq x b⁺)
@[simp] lemma realize_fIsUPair (c a b : Fin n) :
    (fIsUPair c a b).Realize v xs ↔ IsUPair (xs c) (xs a) (xs b) := by
  simp [fIsUPair, IsUPair]

/-- The formula expressing `IsOPair`. -/
def fIsOPair {n : ℕ} (p a b : Fin n) : Fml n :=
  fEx fun s => fEx fun t => fIsUPair s⁺ a⁺⁺ a⁺⁺ ⊓ (fIsUPair t a⁺⁺ b⁺⁺ ⊓ fIsUPair p⁺⁺ s⁺ t)
@[simp] lemma realize_fIsOPair (p a b : Fin n) :
    (fIsOPair p a b).Realize v xs ↔ IsOPair (xs p) (xs a) (xs b) := by
  simp [fIsOPair, IsOPair]

/-- The formula expressing `IsProd`. -/
def fIsProd {n : ℕ} (P X Y : Fin n) : Fml n :=
  fAll fun p => fMem p P⁺ ⇔ fEx fun x => fEx fun y =>
    fMem x⁺ X⁺⁺⁺ ⊓ (fMem y Y⁺⁺⁺ ⊓ fIsOPair p⁺⁺ x⁺ y)
@[simp] lemma realize_fIsProd (P X Y : Fin n) :
    (fIsProd P X Y).Realize v xs ↔ IsProd (xs P) (xs X) (xs Y) := by
  simp [fIsProd, IsProd]

/-- The formula expressing `App`. -/
def fApp {n : ℕ} (f x y : Fin n) : Fml n :=
  fEx fun p => fIsOPair p x⁺ y⁺ ⊓ fMem p f⁺
@[simp] lemma realize_fApp (f x y : Fin n) :
    (fApp f x y).Realize v xs ↔ App (xs f) (xs x) (xs y) := by
  simp [fApp, App]

/-- The formula expressing `App₂`. -/
def fApp₂ {n : ℕ} (f x y z : Fin n) : Fml n :=
  fEx fun p => fIsOPair p x⁺ y⁺ ⊓ fApp f⁺ p z⁺
@[simp] lemma realize_fApp₂ (f x y z : Fin n) :
    (fApp₂ f x y z).Realize v xs ↔ App₂ (xs f) (xs x) (xs y) (xs z) := by
  simp [fApp₂, App₂]

/-- The formula expressing `IsFunc`. -/
def fIsFunc {n : ℕ} (f X Y : Fin n) : Fml n :=
  (fAll fun p => fMem p f⁺ ⟹ fEx fun x => fEx fun y =>
    fMem x⁺ X⁺⁺⁺ ⊓ (fMem y Y⁺⁺⁺ ⊓ fIsOPair p⁺⁺ x⁺ y)) ⊓
  fAll fun x => fMem x X⁺ ⟹ fEx fun y => fApp f⁺⁺ x⁺ y ⊓ (fAll fun z => fApp f⁺⁺⁺ x⁺⁺ z ⟹ fEq z y⁺)
@[simp] lemma realize_fIsFunc (f X Y : Fin n) :
    (fIsFunc f X Y).Realize v xs ↔ IsFunc (xs f) (xs X) (xs Y) := by
  simp [fIsFunc, IsFunc, ExistsUnique]

/-- The formula expressing `IsBij`. -/
def fIsBij {n : ℕ} (f X Y : Fin n) : Fml n :=
  fIsFunc f X Y ⊓ fAll fun y => fMem y Y⁺ ⟹ fEx fun x => (fMem x X⁺⁺ ⊓ fApp f⁺⁺ x y⁺) ⊓
    fAll fun z => (fMem z X⁺⁺⁺ ⊓ fApp f⁺⁺⁺ z y⁺⁺) ⟹ fEq z x⁺
@[simp] lemma realize_fIsBij (f X Y : Fin n) :
    (fIsBij f X Y).Realize v xs ↔ IsBij (xs f) (xs X) (xs Y) := by
  simp [fIsBij, IsBij, ExistsUnique]

/-- The formula expressing `IsInductive`. -/
def fIsInductive {n : ℕ} (w : Fin n) : Fml n :=
  (fEx fun e => fIsEmp e ⊓ fMem e w⁺) ⊓
  fAll fun k => fMem k w⁺ ⟹ fEx fun s => fIsSucc s k⁺ ⊓ fMem s w⁺⁺
@[simp] lemma realize_fIsInductive (w : Fin n) :
    (fIsInductive w).Realize v xs ↔ IsInductive (xs w) := by
  simp [fIsInductive, IsInductive]

/-- The formula expressing `IsOmega`. -/
def fIsOmega {n : ℕ} (w : Fin n) : Fml n :=
  fIsInductive w ⊓ fAll fun z => fIsInductive z ⟹ fSub w⁺ z
@[simp] lemma realize_fIsOmega (w : Fin n) :
    (fIsOmega w).Realize v xs ↔ IsOmega (xs w) := by
  simp [fIsOmega, IsOmega]

/-- The formula expressing `IsPlay`. -/
def fIsPlay {n : ℕ} (p X : Fin n) : Fml n :=
  fEx fun w => fIsOmega w ⊓ fIsFunc p⁺ w X⁺
@[simp] lemma realize_fIsPlay (p X : Fin n) :
    (fIsPlay p X).Realize v xs ↔ IsPlay (xs p) (xs X) := by
  simp [fIsPlay, IsPlay]

/-- The formula expressing `IsRestr`. -/
def fIsRestr {n : ℕ} (s p k : Fin n) : Fml n :=
  fAll fun q => fMem q s⁺ ⇔ (fMem q p⁺ ⊓
  fEx fun i => fEx fun y => fMem i⁺ k⁺⁺⁺ ⊓ fIsOPair q⁺⁺ i⁺ y)
@[simp] lemma realize_fIsRestr (s p k : Fin n) :
    (fIsRestr s p k).Realize v xs ↔ IsRestr (xs s) (xs p) (xs k) := by
  simp [fIsRestr, IsRestr]

/-- The formula expressing `IsFinSeqs`. -/
def fIsFinSeqs {n : ℕ} (S X : Fin n) : Fml n :=
  fEx fun w => fIsOmega w ⊓ fAll fun s => fMem s S⁺⁺ ⇔
    fEx fun k => fMem k w⁺⁺ ⊓ fIsFunc s⁺ k X⁺⁺⁺
@[simp] lemma realize_fIsFinSeqs (S X : Fin n) :
    (fIsFinSeqs S X).Realize v xs ↔ IsFinSeqs (xs S) (xs X) := by
  simp [fIsFinSeqs, IsFinSeqs]

/-- The formula expressing `IsSnoc`. -/
def fIsSnoc {n : ℕ} (t s a : Fin n) : Fml n :=
  fEx fun k => fEx fun Y => fEx fun p => fIsFunc s⁺⁺⁺ k⁺⁺ Y⁺ ⊓ (fIsOPair p k⁺⁺ a⁺⁺⁺ ⊓
    fAll fun q => fMem q t⁺⁺⁺⁺ ⇔ (fMem q s⁺⁺⁺⁺ ⊔ fEq q p⁺))
@[simp] lemma realize_fIsSnoc (t s a : Fin n) :
    (fIsSnoc t s a).Realize v xs ↔ IsSnoc (xs t) (xs s) (xs a) := by
  simp [fIsSnoc, IsSnoc]

/-- The formula expressing `IsTwo`. -/
def fIsTwo {n : ℕ} (t : Fin n) : Fml n :=
  fEx fun z => fEx fun o => fIsEmp z⁺ ⊓ (fIsSucc o z⁺ ⊓ fIsUPair t⁺⁺ z⁺ o)
@[simp] lemma realize_fIsTwo (t : Fin n) :
    (fIsTwo t).Realize v xs ↔ IsTwo (xs t) := by
  simp [fIsTwo, IsTwo]

/-- The formula expressing `IsEvenNat`. -/
def fIsEvenNat {n : ℕ} (k : Fin n) : Fml n :=
  fEx fun w => fEx fun e => fEx fun z => fIsOmega w⁺⁺ ⊓ (fMem k⁺⁺⁺ w⁺⁺ ⊓ (fIsEmp z ⊓
  (fMem z e⁺ ⊓ (fMem k⁺⁺⁺ e⁺ ⊓ fAll fun i => fAll fun s =>
    fMem i⁺ k⁺⁺⁺⁺⁺ ⟹ (fIsSucc s i⁺ ⟹ (fMem s e⁺⁺⁺ ⇔ ∼(fMem i⁺ e⁺⁺⁺)))))))
@[simp] lemma realize_fIsEvenNat (k : Fin n) :
    (fIsEvenNat k).Realize v xs ↔ IsEvenNat (xs k) := by
  simp [fIsEvenNat, IsEvenNat]

/-- The formula expressing `IsStrategy`. -/
def fIsStrategy {n : ℕ} (σ X : Fin n) : Fml n :=
  fEx fun S => fEx fun w => fIsOmega w ⊓ ((fAll fun s => fMem s S⁺⁺ ⇔
  fEx fun k => fMem k w⁺⁺ ⊓ fIsFunc s⁺ k X⁺⁺⁺⁺) ⊓ fIsFunc σ⁺⁺ S⁺ X⁺⁺)
@[simp] lemma realize_fIsStrategy (σ X : Fin n) :
    (fIsStrategy σ X).Realize v xs ↔ IsStrategy (xs σ) (xs X) := by
  simp [fIsStrategy, IsStrategy]

/-- The formula expressing `FollowsAt`. -/
def fFollowsAt {n : ℕ} (σ p k : Fin n) : Fml n :=
  fEx fun s => fEx fun y =>
  fIsRestr s⁺ p⁺⁺ k⁺⁺ ⊓ (fApp σ⁺⁺ s⁺ y ⊓ fApp p⁺⁺ k⁺⁺ y)
@[simp] lemma realize_fFollowsAt (σ p k : Fin n) :
    (fFollowsAt σ p k).Realize v xs ↔ FollowsAt (xs σ) (xs p) (xs k) := by
  simp [fFollowsAt, FollowsAt]

/-- The formula expressing `FollowsI`. -/
def fFollowsI {n : ℕ} (σ p : Fin n) : Fml n :=
  fAll fun w => fAll fun k =>
  fIsOmega w⁺ ⟹ (fMem k w⁺ ⟹ (fIsEvenNat k ⟹ fFollowsAt σ⁺⁺ p⁺⁺ k))
@[simp] lemma realize_fFollowsI (σ p : Fin n) :
    (fFollowsI σ p).Realize v xs ↔ FollowsI (xs σ) (xs p) := by
  simp [fFollowsI, FollowsI]

/-- The formula expressing `FollowsII`. -/
def fFollowsII {n : ℕ} (σ p : Fin n) : Fml n :=
  fAll fun w => fAll fun k =>
  fIsOmega w⁺ ⟹ (fMem k w⁺ ⟹ (∼(fIsEvenNat k) ⟹ fFollowsAt σ⁺⁺ p⁺⁺ k))
@[simp] lemma realize_fFollowsII (σ p : Fin n) :
    (fFollowsII σ p).Realize v xs ↔ FollowsII (xs σ) (xs p) := by
  simp [fFollowsII, FollowsII]

/-- The formula expressing `Determined`. -/
def fDetermined {n : ℕ} (X A : Fin n) : Fml n :=
  (fEx fun σ => fIsStrategy σ X⁺ ⊓
    fAll fun p => fIsPlay p X⁺⁺ ⟹ (fFollowsI σ⁺ p ⟹ fMem p A⁺⁺)) ⊔
  (fEx fun σ => fIsStrategy σ X⁺ ⊓
    fAll fun p => fIsPlay p X⁺⁺ ⟹ (fFollowsII σ⁺ p ⟹ ∼(fMem p A⁺⁺)))
@[simp] lemma realize_fDetermined (X A : Fin n) :
    (fDetermined X A).Realize v xs ↔ Determined (xs X) (xs A) := by
  simp [fDetermined, Determined]

/-! ### Complete ordered fields -/

/-- Replace the six components of `K`. -/
def FieldData.map {α β : Type*} (f : α → β) (K : FieldData α) : FieldData β :=
  ⟨f K.R, f K.add, f K.mul, f K.le, f K.zero, f K.one⟩

/-- The same variables, under a new quantifier. -/
def FieldData.up {n : ℕ} (K : FieldData (Fin n)) : FieldData (Fin (n + 1)) := K.map Fin.castSucc

omit [setLang.Structure M] in
@[simp] lemma FieldData.map_up (K : FieldData (Fin n)) (x : M) :
    K.up.map (Fin.snoc xs x) = K.map xs := by
  simp [FieldData.up, FieldData.map]

section
variable {α β : Type*} (f : α → β) (K : FieldData α)
@[simp] lemma FieldData.map_R : (K.map f).R = f K.R := rfl
@[simp] lemma FieldData.map_add : (K.map f).add = f K.add := rfl
@[simp] lemma FieldData.map_mul : (K.map f).mul = f K.mul := rfl
@[simp] lemma FieldData.map_le : (K.map f).le = f K.le := rfl
@[simp] lemma FieldData.map_zero : (K.map f).zero = f K.zero := rfl
@[simp] lemma FieldData.map_one : (K.map f).one = f K.one := rfl
end

@[simp] lemma FieldData.up_R (K : FieldData (Fin n)) : K.up.R = K.R⁺ := rfl
@[simp] lemma FieldData.up_add (K : FieldData (Fin n)) : K.up.add = K.add⁺ := rfl
@[simp] lemma FieldData.up_mul (K : FieldData (Fin n)) : K.up.mul = K.mul⁺ := rfl
@[simp] lemma FieldData.up_le (K : FieldData (Fin n)) : K.up.le = K.le⁺ := rfl
@[simp] lemma FieldData.up_zero (K : FieldData (Fin n)) : K.up.zero = K.zero⁺ := rfl
@[simp] lemma FieldData.up_one (K : FieldData (Fin n)) : K.up.one = K.one⁺ := rfl

/-- The formula expressing `IsOp`. -/
def fIsOp {n : ℕ} (o X : Fin n) : Fml n :=
  fEx fun P => fIsProd P X⁺ X⁺ ⊓ fIsFunc o⁺ P X⁺
@[simp] lemma realize_fIsOp (o X : Fin n) :
    (fIsOp o X).Realize v xs ↔ IsOp (xs o) (xs X) := by
  simp [fIsOp, IsOp]

/-- The formula expressing `IsCommMonoid`. -/
def fIsCommMonoid {n : ℕ} (X o e : Fin n) : Fml n :=
  fIsOp o X ⊓ (fMem e X ⊓
  ((fAll fun x => fAll fun y => fAll fun z => fMem x⁺⁺ X⁺⁺⁺ ⟹ (fMem y⁺ X⁺⁺⁺ ⟹
    (fApp₂ o⁺⁺⁺ x⁺⁺ y⁺ z ⟹ fApp₂ o⁺⁺⁺ y⁺ x⁺⁺ z))) ⊓
  ((fAll fun x => fAll fun y => fAll fun z => fAll fun a => fAll fun b => fAll fun c =>
    fMem x⁺⁺⁺⁺⁺ X⁺⁺⁺⁺⁺⁺ ⟹ (fMem y⁺⁺⁺⁺ X⁺⁺⁺⁺⁺⁺ ⟹ (fMem z⁺⁺⁺ X⁺⁺⁺⁺⁺⁺ ⟹
    (fApp₂ o⁺⁺⁺⁺⁺⁺ x⁺⁺⁺⁺⁺ y⁺⁺⁺⁺ a⁺⁺ ⟹ (fApp₂ o⁺⁺⁺⁺⁺⁺ a⁺⁺ z⁺⁺⁺ c ⟹
    (fApp₂ o⁺⁺⁺⁺⁺⁺ y⁺⁺⁺⁺ z⁺⁺⁺ b⁺ ⟹ fApp₂ o⁺⁺⁺⁺⁺⁺ x⁺⁺⁺⁺⁺ b⁺ c)))))) ⊓
  fAll fun x => fMem x X⁺ ⟹ fApp₂ o⁺ x e⁺ x)))
@[simp] lemma realize_fIsCommMonoid (X o e : Fin n) :
    (fIsCommMonoid X o e).Realize v xs ↔ IsCommMonoid (xs X) (xs o) (xs e) := by
  simp [fIsCommMonoid, IsCommMonoid]

/-- The formula expressing `IsLub`. -/
def fIsLub {n : ℕ} (K : FieldData (Fin n)) (B r : Fin n) : Fml n :=
  fMem r K.R ⊓ ((fAll fun x => fMem x B⁺ ⟹ fApp K.le⁺ x r⁺) ⊓
  fAll fun b => fMem b K.R⁺ ⟹ ((fAll fun x => fMem x B⁺⁺ ⟹ fApp K.le⁺⁺ x b⁺) ⟹ fApp K.le⁺ r⁺ b))
@[simp] lemma realize_fIsLub (K : FieldData (Fin n)) (B r : Fin n) :
    (fIsLub K B r).Realize v xs ↔ IsLub (K.map xs) (xs B) (xs r) := by
  simp [fIsLub, IsLub]

/-- The formula expressing `IsGlb`. -/
def fIsGlb {n : ℕ} (K : FieldData (Fin n)) (B r : Fin n) : Fml n :=
  fMem r K.R ⊓ ((fAll fun x => fMem x B⁺ ⟹ fApp K.le⁺ r⁺ x) ⊓
  fAll fun b => fMem b K.R⁺ ⟹ ((fAll fun x => fMem x B⁺⁺ ⟹ fApp K.le⁺⁺ b⁺ x) ⟹ fApp K.le⁺ b r⁺))
@[simp] lemma realize_fIsGlb (K : FieldData (Fin n)) (B r : Fin n) :
    (fIsGlb K B r).Realize v xs ↔ IsGlb (K.map xs) (xs B) (xs r) := by
  simp [fIsGlb, IsGlb]

/-- The formula expressing `IsField`. -/
def fIsField {n : ℕ} (K : FieldData (Fin n)) : Fml n :=
  fIsCommMonoid K.R K.add K.zero ⊓ (fIsCommMonoid K.R K.mul K.one ⊓ (∼(fEq K.zero K.one) ⊓
  ((fAll fun x => fMem x K.R⁺ ⟹ fEx fun y => fMem y K.R⁺⁺ ⊓ fApp₂ K.add⁺⁺ x⁺ y K.zero⁺⁺) ⊓
  ((fAll fun x => fMem x K.R⁺ ⟹ (∼(fEq x K.zero⁺) ⟹
    fEx fun y => fMem y K.R⁺⁺ ⊓ fApp₂ K.mul⁺⁺ x⁺ y K.one⁺⁺)) ⊓
  fAll fun x => fAll fun y => fAll fun z => fAll fun s => fAll fun a => fAll fun b => fAll fun c =>
    fMem x⁺⁺⁺⁺⁺⁺ K.R⁺⁺⁺⁺⁺⁺⁺ ⟹ (fMem y⁺⁺⁺⁺⁺ K.R⁺⁺⁺⁺⁺⁺⁺ ⟹ (fMem z⁺⁺⁺⁺ K.R⁺⁺⁺⁺⁺⁺⁺ ⟹
    (fApp₂ K.add⁺⁺⁺⁺⁺⁺⁺ y⁺⁺⁺⁺⁺ z⁺⁺⁺⁺ s⁺⁺⁺ ⟹ (fApp₂ K.mul⁺⁺⁺⁺⁺⁺⁺ x⁺⁺⁺⁺⁺⁺ s⁺⁺⁺ c ⟹
    (fApp₂ K.mul⁺⁺⁺⁺⁺⁺⁺ x⁺⁺⁺⁺⁺⁺ y⁺⁺⁺⁺⁺ a⁺⁺ ⟹ (fApp₂ K.mul⁺⁺⁺⁺⁺⁺⁺ x⁺⁺⁺⁺⁺⁺ z⁺⁺⁺⁺ b⁺ ⟹
    fApp₂ K.add⁺⁺⁺⁺⁺⁺⁺ a⁺⁺ b⁺ c))))))))))
@[simp] lemma realize_fIsField (K : FieldData (Fin n)) :
    (fIsField K).Realize v xs ↔ IsField (K.map xs) := by
  simp [fIsField, IsField]

/-- The formula expressing `IsFieldOrder`. -/
def fIsFieldOrder {n : ℕ} (K : FieldData (Fin n)) : Fml n :=
  (fAll fun x => fAll fun y => fMem x⁺ K.R⁺⁺ ⟹ (fMem y K.R⁺⁺ ⟹
    (fApp K.le⁺⁺ x⁺ y ⊔ fApp K.le⁺⁺ y x⁺))) ⊓
  ((fAll fun x => fAll fun y => fMem x⁺ K.R⁺⁺ ⟹ (fMem y K.R⁺⁺ ⟹
    (fApp K.le⁺⁺ x⁺ y ⟹ (fApp K.le⁺⁺ y x⁺ ⟹ fEq x⁺ y)))) ⊓
  ((fAll fun x => fAll fun y => fAll fun z => fMem x⁺⁺ K.R⁺⁺⁺ ⟹ (fMem y⁺ K.R⁺⁺⁺ ⟹
    (fMem z K.R⁺⁺⁺ ⟹ (fApp K.le⁺⁺⁺ x⁺⁺ y⁺ ⟹ (fApp K.le⁺⁺⁺ y⁺ z ⟹ fApp K.le⁺⁺⁺ x⁺⁺ z))))) ⊓
  ((fAll fun x => fAll fun y => fAll fun z => fAll fun a => fAll fun b =>
    fMem x⁺⁺⁺⁺ K.R⁺⁺⁺⁺⁺ ⟹ (fMem y⁺⁺⁺ K.R⁺⁺⁺⁺⁺ ⟹ (fMem z⁺⁺ K.R⁺⁺⁺⁺⁺ ⟹
    (fApp K.le⁺⁺⁺⁺⁺ x⁺⁺⁺⁺ y⁺⁺⁺ ⟹ (fApp₂ K.add⁺⁺⁺⁺⁺ x⁺⁺⁺⁺ z⁺⁺ a⁺ ⟹
    (fApp₂ K.add⁺⁺⁺⁺⁺ y⁺⁺⁺ z⁺⁺ b ⟹ fApp K.le⁺⁺⁺⁺⁺ a⁺ b)))))) ⊓
  fAll fun x => fAll fun y => fAll fun a => fMem x⁺⁺ K.R⁺⁺⁺ ⟹ (fMem y⁺ K.R⁺⁺⁺ ⟹
    (fApp K.le⁺⁺⁺ K.zero⁺⁺⁺ x⁺⁺ ⟹ (fApp K.le⁺⁺⁺ K.zero⁺⁺⁺ y⁺ ⟹
    (fApp₂ K.mul⁺⁺⁺ x⁺⁺ y⁺ a ⟹ fApp K.le⁺⁺⁺ K.zero⁺⁺⁺ a)))))))
@[simp] lemma realize_fIsFieldOrder (K : FieldData (Fin n)) :
    (fIsFieldOrder K).Realize v xs ↔ IsFieldOrder (K.map xs) := by
  simp [fIsFieldOrder, IsFieldOrder]

/-- The formula expressing `IsRealField`. -/
def fIsRealField {n : ℕ} (K : FieldData (Fin n)) : Fml n :=
  fIsField K ⊓ (fIsFieldOrder K ⊓
  fAll fun B => fSub B K.R⁺ ⟹ ((fEx fun x => fMem x B⁺) ⟹
    ((fEx fun b => fMem b K.R⁺⁺ ⊓ fAll fun x => fMem x B⁺⁺ ⟹ fApp K.le⁺⁺⁺ x b⁺) ⟹
    fEx fun r => fIsLub K.up.up B⁺ r)))
@[simp] lemma realize_fIsRealField (K : FieldData (Fin n)) :
    (fIsRealField K).Realize v xs ↔ IsRealField (K.map xs) := by
  simp [fIsRealField, IsRealField]

/-! ### Blackwell games -/

/-- The formula expressing `IsMoves`. -/
def fIsMoves {n : ℕ} (Z : Fin n) : Fml n :=
  fEx fun t => fIsTwo t ⊓ fIsProd Z⁺ t t
@[simp] lemma realize_fIsMoves (Z : Fin n) :
    (fIsMoves Z).Realize v xs ↔ IsMoves (xs Z) := by
  simp [fIsMoves, IsMoves]

/-- The formula expressing `IsDist`. -/
def fIsDist {n : ℕ} (K : FieldData (Fin n)) (p : Fin n) : Fml n :=
  fEx fun t => fEx fun z => fEx fun o => fEx fun x => fEx fun y =>
    fIsEmp z⁺⁺⁺ ⊓ (fIsSucc o⁺⁺ z⁺⁺⁺ ⊓ (fIsUPair t⁺⁺⁺⁺ z⁺⁺⁺ o⁺⁺ ⊓ (fIsFunc p⁺⁺⁺⁺⁺ t⁺⁺⁺⁺ K.R⁺⁺⁺⁺⁺ ⊓
    (fApp p⁺⁺⁺⁺⁺ z⁺⁺⁺ x⁺ ⊓ (fApp p⁺⁺⁺⁺⁺ o⁺⁺ y ⊓ (fApp₂ K.add⁺⁺⁺⁺⁺ x⁺ y K.one⁺⁺⁺⁺⁺ ⊓
    (fApp K.le⁺⁺⁺⁺⁺ K.zero⁺⁺⁺⁺⁺ x⁺ ⊓ (fApp K.le⁺⁺⁺⁺⁺ x⁺ K.one⁺⁺⁺⁺⁺ ⊓
    (fApp K.le⁺⁺⁺⁺⁺ K.zero⁺⁺⁺⁺⁺ y ⊓ fApp K.le⁺⁺⁺⁺⁺ y K.one⁺⁺⁺⁺⁺)))))))))
@[simp] lemma realize_fIsDist (K : FieldData (Fin n)) (p : Fin n) :
    (fIsDist K p).Realize v xs ↔ IsDist (K.map xs) (xs p) := by
  simp [fIsDist, IsDist]

/-- The formula expressing `IsBehavioral`. -/
def fIsBehavioral {n : ℕ} (K : FieldData (Fin n)) (Z α : Fin n) : Fml n :=
  fEx fun S => fEx fun D => fIsFinSeqs S⁺ Z⁺⁺ ⊓
    ((fAll fun p => fMem p D⁺ ⇔ fIsDist K.up.up.up p) ⊓ fIsFunc α⁺⁺ S⁺ D)
@[simp] lemma realize_fIsBehavioral (K : FieldData (Fin n)) (Z α : Fin n) :
    (fIsBehavioral K Z α).Realize v xs ↔ IsBehavioral (K.map xs) (xs Z) (xs α) := by
  simp [fIsBehavioral, IsBehavioral]

/-- The formula expressing `BitProb`. -/
def fBitProb {n : ℕ} (α h a x : Fin n) : Fml n :=
  fEx fun p => fApp α⁺ h⁺ p ⊓ fApp p a⁺ x⁺
@[simp] lemma realize_fBitProb (α h a x : Fin n) :
    (fBitProb α h a x).Realize v xs ↔ BitProb (xs α) (xs h) (xs a) (xs x) := by
  simp [fBitProb, BitProb]

/-- The formula expressing `IsPairWeight`. -/
def fIsPairWeight {n : ℕ} (K : FieldData (Fin n)) (Z α β w : Fin n) : Fml n :=
  fEx fun S => fIsFinSeqs S Z⁺ ⊓ (fIsFunc w⁺ S K.R⁺ ⊓
    ((fAll fun e => fIsEmp e ⟹ fApp w⁺⁺ e K.one⁺⁺) ⊓
    fAll fun h => fAll fun c => fAll fun h' => fAll fun a => fAll fun b => fAll fun x =>
    fAll fun y => fAll fun u => fAll fun t => fAll fun q =>
      fMem h⁺⁺⁺⁺⁺⁺⁺⁺⁺ S⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ ⟹ (fMem c⁺⁺⁺⁺⁺⁺⁺⁺ Z⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ ⟹
      (fIsOPair c⁺⁺⁺⁺⁺⁺⁺⁺ a⁺⁺⁺⁺⁺⁺ b⁺⁺⁺⁺⁺ ⟹ (fIsSnoc h'⁺⁺⁺⁺⁺⁺⁺ h⁺⁺⁺⁺⁺⁺⁺⁺⁺ c⁺⁺⁺⁺⁺⁺⁺⁺ ⟹
      (fBitProb α⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ h⁺⁺⁺⁺⁺⁺⁺⁺⁺ a⁺⁺⁺⁺⁺⁺ x⁺⁺⁺⁺ ⟹
      (fBitProb β⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ h⁺⁺⁺⁺⁺⁺⁺⁺⁺ b⁺⁺⁺⁺⁺ y⁺⁺⁺ ⟹
      (fApp w⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ h⁺⁺⁺⁺⁺⁺⁺⁺⁺ u⁺⁺ ⟹ (fApp₂ K.mul⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ u⁺⁺ x⁺⁺⁺⁺ q ⟹
      (fApp₂ K.mul⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ q y⁺⁺⁺ t⁺ ⟹ fApp w⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ h'⁺⁺⁺⁺⁺⁺⁺ t⁺))))))))))
@[simp] lemma realize_fIsPairWeight (K : FieldData (Fin n)) (Z α β w : Fin n) :
    (fIsPairWeight K Z α β w).Realize v xs ↔
      IsPairWeight (K.map xs) (xs Z) (xs α) (xs β) (xs w) := by
  simp [fIsPairWeight, IsPairWeight]

/-- The formula expressing `IsFinSum`. -/
def fIsFinSum {n : ℕ} (K : FieldData (Fin n)) (f D r : Fin n) : Fml n :=
  fEx fun w => fEx fun k => fEx fun k' => fEx fun e => fEx fun s =>
    fIsOmega w⁺⁺⁺⁺ ⊓ (fMem k⁺⁺⁺ w⁺⁺⁺⁺ ⊓ (fIsSucc k'⁺⁺ k⁺⁺⁺ ⊓
    (fIsBij e⁺ k⁺⁺⁺ D⁺⁺⁺⁺⁺ ⊓ (fIsFunc s k'⁺⁺ K.R⁺⁺⁺⁺⁺ ⊓
    ((fEx fun z => fIsEmp z ⊓ fApp s⁺ z K.zero⁺⁺⁺⁺⁺⁺) ⊓
    ((fAll fun i => fMem i k⁺⁺⁺⁺ ⟹
      fEx fun i' => fEx fun d => fEx fun a => fEx fun b => fEx fun c =>
        fIsSucc i'⁺⁺⁺⁺ i⁺⁺⁺⁺⁺ ⊓ (fApp e⁺⁺⁺⁺⁺⁺⁺ i⁺⁺⁺⁺⁺ d⁺⁺⁺ ⊓
        (fApp f⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ d⁺⁺⁺ a⁺⁺ ⊓ (fApp s⁺⁺⁺⁺⁺⁺ i⁺⁺⁺⁺⁺ b⁺ ⊓
        (fApp₂ K.add⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺⁺ b⁺ a⁺⁺ c ⊓ fApp s⁺⁺⁺⁺⁺⁺ i'⁺⁺⁺⁺ c))))) ⊓
    fApp s k⁺⁺⁺ r⁺⁺⁺⁺⁺))))))
@[simp] lemma realize_fIsFinSum (K : FieldData (Fin n)) (f D r : Fin n) :
    (fIsFinSum K f D r).Realize v xs ↔ IsFinSum (K.map xs) (xs f) (xs D) (xs r) := by
  simp [fIsFinSum, IsFinSum]

/-- The formula expressing `IsClosedSet`. -/
def fIsClosedSet {n : ℕ} (Z F : Fin n) : Fml n :=
  (fAll fun x => fMem x F⁺ ⟹ fIsPlay x Z⁺) ⊓
  fAll fun x => fIsPlay x Z⁺ ⟹ (∼(fMem x F⁺) ⟹ fEx fun w => fEx fun k => fEx fun s =>
    fIsOmega w⁺⁺ ⊓ (fMem k⁺ w⁺⁺ ⊓ (fIsRestr s x⁺⁺⁺ k⁺ ⊓
      fAll fun y => fMem y F⁺⁺⁺⁺⁺ ⟹ ∼(fIsRestr s⁺ y k⁺⁺))))
@[simp] lemma realize_fIsClosedSet (Z F : Fin n) :
    (fIsClosedSet Z F).Realize v xs ↔ IsClosedSet (xs Z) (xs F) := by
  simp [fIsClosedSet, IsClosedSet]

/-- The formula expressing `IsLevel`. -/
def fIsLevel {n : ℕ} (F m D : Fin n) : Fml n :=
  fAll fun s => fMem s D⁺ ⇔ fEx fun x => fMem x F⁺⁺ ⊓ fIsRestr s⁺ x m⁺⁺
@[simp] lemma realize_fIsLevel (F m D : Fin n) :
    (fIsLevel F m D).Realize v xs ↔ IsLevel (xs F) (xs m) (xs D) := by
  simp [fIsLevel, IsLevel]

/-- The formula expressing `IsClosedWeight`. -/
def fIsClosedWeight {n : ℕ} (K : FieldData (Fin n)) (w F r : Fin n) : Fml n :=
  fEx fun B => (fAll fun x => fMem x B⁺ ⇔ fEx fun o => fEx fun m => fEx fun D =>
      fIsOmega o⁺⁺ ⊓ (fMem m⁺ o⁺⁺ ⊓ (fIsLevel F⁺⁺⁺⁺⁺ m⁺ D ⊓
        fIsFinSum K.up.up.up.up.up w⁺⁺⁺⁺⁺ D x⁺⁺⁺))) ⊓
    fIsGlb K.up B r⁺
@[simp] lemma realize_fIsClosedWeight (K : FieldData (Fin n)) (w F r : Fin n) :
    (fIsClosedWeight K w F r).Realize v xs ↔ IsClosedWeight (K.map xs) (xs w) (xs F) (xs r) := by
  simp [fIsClosedWeight, IsClosedWeight]

/-- The formula expressing `IsInnerWeight`. -/
def fIsInnerWeight {n : ℕ} (K : FieldData (Fin n)) (Z w A r : Fin n) : Fml n :=
  fEx fun B => (fAll fun x => fMem x B⁺ ⇔ fEx fun F =>
      fSub F A⁺⁺⁺ ⊓ (fIsClosedSet Z⁺⁺⁺ F ⊓ fIsClosedWeight K.up.up.up w⁺⁺⁺ F x⁺)) ⊓
    fIsLub K.up B r⁺
@[simp] lemma realize_fIsInnerWeight (K : FieldData (Fin n)) (Z w A r : Fin n) :
    (fIsInnerWeight K Z w A r).Realize v xs ↔
      IsInnerWeight (K.map xs) (xs Z) (xs w) (xs A) (xs r) := by
  simp [fIsInnerWeight, IsInnerWeight]

/-- The formula expressing `IsOuterWeight`. -/
def fIsOuterWeight {n : ℕ} (K : FieldData (Fin n)) (Z w A r : Fin n) : Fml n :=
  fEx fun C => fEx fun x => (fAll fun p => fMem p C⁺⁺ ⇔ (fIsPlay p Z⁺⁺⁺ ⊓ ∼(fMem p A⁺⁺⁺))) ⊓
    (fIsInnerWeight K.up.up Z⁺⁺ w⁺⁺ C⁺ x ⊓ (fMem r⁺⁺ K.R⁺⁺ ⊓ fApp₂ K.add⁺⁺ r⁺⁺ x K.one⁺⁺))
@[simp] lemma realize_fIsOuterWeight (K : FieldData (Fin n)) (Z w A r : Fin n) :
    (fIsOuterWeight K Z w A r).Realize v xs ↔
      IsOuterWeight (K.map xs) (xs Z) (xs w) (xs A) (xs r) := by
  simp [fIsOuterWeight, IsOuterWeight]

/-- The formula expressing `IsInnerProb`. -/
def fIsInnerProb {n : ℕ} (K : FieldData (Fin n)) (Z α β E r : Fin n) : Fml n :=
  fEx fun w => fIsPairWeight K.up Z⁺ α⁺ β⁺ w ⊓ fIsInnerWeight K.up Z⁺ w E⁺ r⁺
@[simp] lemma realize_fIsInnerProb (K : FieldData (Fin n)) (Z α β E r : Fin n) :
    (fIsInnerProb K Z α β E r).Realize v xs ↔
      IsInnerProb (K.map xs) (xs Z) (xs α) (xs β) (xs E) (xs r) := by
  simp [fIsInnerProb, IsInnerProb]

/-- The formula expressing `IsOuterProb`. -/
def fIsOuterProb {n : ℕ} (K : FieldData (Fin n)) (Z α β E r : Fin n) : Fml n :=
  fEx fun w => fIsPairWeight K.up Z⁺ α⁺ β⁺ w ⊓ fIsOuterWeight K.up Z⁺ w E⁺ r⁺
@[simp] lemma realize_fIsOuterProb (K : FieldData (Fin n)) (Z α β E r : Fin n) :
    (fIsOuterProb K Z α β E r).Realize v xs ↔
      IsOuterProb (K.map xs) (xs Z) (xs α) (xs β) (xs E) (xs r) := by
  simp [fIsOuterProb, IsOuterProb]

/-- The formula expressing `IsLowerValue`. -/
def fIsLowerValue {n : ℕ} (K : FieldData (Fin n)) (Z E v₀ : Fin n) : Fml n :=
  fEx fun A => (fAll fun a => fMem a A⁺ ⇔ fEx fun α => fIsBehavioral K.up.up.up Z⁺⁺⁺ α ⊓
      fEx fun B => (fAll fun x => fMem x B⁺ ⇔ fEx fun β =>
          fIsBehavioral K.up.up.up.up.up.up Z⁺⁺⁺⁺⁺⁺ β ⊓
          fIsInnerProb K.up.up.up.up.up.up Z⁺⁺⁺⁺⁺⁺ α⁺⁺⁺ β E⁺⁺⁺⁺⁺⁺ x⁺) ⊓
        fIsGlb K.up.up.up.up B a⁺⁺) ⊓
    fIsLub K.up A v₀⁺
@[simp] lemma realize_fIsLowerValue (K : FieldData (Fin n)) (Z E v₀ : Fin n) :
    (fIsLowerValue K Z E v₀).Realize v xs ↔ IsLowerValue (K.map xs) (xs Z) (xs E) (xs v₀) := by
  simp [fIsLowerValue, IsLowerValue]

/-- The formula expressing `IsUpperValue`. -/
def fIsUpperValue {n : ℕ} (K : FieldData (Fin n)) (Z E v₀ : Fin n) : Fml n :=
  fEx fun A => (fAll fun a => fMem a A⁺ ⇔ fEx fun β => fIsBehavioral K.up.up.up Z⁺⁺⁺ β ⊓
      fEx fun B => (fAll fun x => fMem x B⁺ ⇔ fEx fun α =>
          fIsBehavioral K.up.up.up.up.up.up Z⁺⁺⁺⁺⁺⁺ α ⊓
          fIsOuterProb K.up.up.up.up.up.up Z⁺⁺⁺⁺⁺⁺ α β⁺⁺⁺ E⁺⁺⁺⁺⁺⁺ x⁺) ⊓
        fIsLub K.up.up.up.up B a⁺⁺) ⊓
    fIsGlb K.up A v₀⁺
@[simp] lemma realize_fIsUpperValue (K : FieldData (Fin n)) (Z E v₀ : Fin n) :
    (fIsUpperValue K Z E v₀).Realize v xs ↔ IsUpperValue (K.map xs) (xs Z) (xs E) (xs v₀) := by
  simp [fIsUpperValue, IsUpperValue]

/-- The formula expressing `BlackwellIn`. -/
def fBlackwellIn {n : ℕ} (K : FieldData (Fin n)) : Fml n :=
  fAll fun Z => fAll fun E => fIsMoves Z⁺ ⟹ ((fAll fun p => fMem p E⁺ ⟹ fIsPlay p Z⁺⁺) ⟹
    fEx fun r => fIsLowerValue K.up.up.up Z⁺⁺ E⁺ r ⊓ fIsUpperValue K.up.up.up Z⁺⁺ E⁺ r)
@[simp] lemma realize_fBlackwellIn (K : FieldData (Fin n)) :
    (fBlackwellIn K).Realize v xs ↔ BlackwellIn (K.map xs) := by
  simp [fBlackwellIn, BlackwellIn]

/-! ### The sentences -/

/-- Six new variables for the components of a field. -/
def fieldVars : FieldData (Fin 6) := ⟨0, 1, 2, 3, 4, 5⟩

/-- `∀ R add mul le zero one, φ` -/
def allFields (φ : Fml 6) : setLang.Sentence := φ.alls

lemma realize_allFields (φ : Fml 6) :
    M ⊨ allFields φ ↔ ∀ K : FieldData M, φ.Realize default
      ![K.R, K.add, K.mul, K.le, K.zero, K.one] := by
  unfold allFields Sentence.Realize
  rw [BoundedFormula.realize_alls]
  constructor
  · intro h K; exact h _
  · intro h xs
    have := h ⟨xs 0, xs 1, xs 2, xs 3, xs 4, xs 5⟩
    convert this using 1
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl

omit [setLang.Structure M] in
lemma fieldVars_map (K : FieldData M) :
    fieldVars.map ![K.R, K.add, K.mul, K.le, K.zero, K.one] = K := rfl

/-- The sentence expressing `BlackwellDet`. -/
def blackwellSentence : setLang.Sentence :=
  allFields (fIsRealField fieldVars ⟹ fBlackwellIn fieldVars)

theorem realize_blackwellSentence : M ⊨ blackwellSentence ↔ BlackwellDet M := by
  unfold blackwellSentence BlackwellDet
  rw [realize_allFields]
  simp only [BoundedFormula.realize_imp, realize_fIsRealField, realize_fBlackwellIn, fieldVars_map]

/-- The sentence expressing `AD`. -/
def adSentence : setLang.Sentence :=
  fAll fun w => fAll fun A => fIsOmega w⁺ ⟹ ((fAll fun p => fMem p A⁺ ⟹ fIsPlay p w⁺⁺) ⟹
    fDetermined w⁺ A)

theorem realize_adSentence : M ⊨ adSentence ↔ AD M := by
  simp only [adSentence, AD, Sentence.Realize, Formula.Realize, realize_fAll,
    BoundedFormula.realize_imp, realize_fIsOmega, realize_fMem, realize_fIsPlay,
    realize_fDetermined]
  exact Iff.rfl

end Blackwell
