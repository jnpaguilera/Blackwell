import Blackwell.ZF
import Blackwell.BlackwellGames

/-!
# The main statement

`DeterminacyStatement` says that in every model of ZF, binary Blackwell determinacy implies the
axiom of determinacy.

The axiom of determinacy was introduced by J. Mycielski and H. Steinhaus, *A mathematical axiom
contradicting the axiom of choice*. It concerns the alternating games of D. Gale and F. M. Stewart,
*Infinite games with perfect information*.

These are definitions. A model of ZF is an arbitrary structure satisfying the axioms. It may be
ill-founded, and its natural numbers may be nonstandard.
-/

open FirstOrder Language

universe u

namespace Blackwell

variable (M : Type u) [setLang.Structure M]

/-- **Binary Blackwell determinacy**: for every set `E ⊆ (2 × 2)^ω`, the lower and upper values of
the Blackwell game with winning set `E` agree. The values are computed in the real numbers, that is,
in an arbitrary complete ordered field. -/
def BlackwellDet : Prop := ∀ K : FieldData M, IsRealField K → BlackwellIn K

/-- **The axiom of determinacy**: every game of length `ω` with natural-number moves is
determined. -/
def AD : Prop := ∀ w A : M, IsOmega w → (∀ p, p ε A → IsPlay p w) → Determined w A

/-- In every model of ZF, binary Blackwell determinacy implies the axiom of determinacy. -/
def DeterminacyStatement : Prop :=
  ∀ (M : Type u) [setLang.Structure M] [Nonempty M], M ⊨ ZF → BlackwellDet M → AD M

end Blackwell
