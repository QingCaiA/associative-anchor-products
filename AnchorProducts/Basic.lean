import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The partial product and its comparison domain. All vectors are columns. -/

namespace AnchorProducts

abbrev V (F : Type) := Fin 3 → F
abbrev Form (F : Type) [Field F] := V F →ₗ[F] V F →ₗ[F] F
abbrev Cross (F : Type) [Field F] := V F →ₗ[F] V F →ₗ[F] V F

variable {F : Type} [Field F]

/-- Algebraic properties proved for the explicit matrix constructions in Matrix.lean. -/
structure Laws (C : Cross F) (B : Form F) : Prop where
  symm : ∀ x y, B x y = B y x
  nondeg : ∀ x, (∀ y, B x y = 0) → x = 0
  alt : ∀ x, C x x = 0
  cyclic : ∀ x y z, B (C x y) z = B x (C y z)
  triple : ∀ x y z, C x (C y z) = B x z • y - B x y • z

/-- The quotient, used as a partial operation by requiring nonzero denominators. -/
def product (C : Cross F) (D : Form F) (x y : V F) : V F :=
  (1 + D x y)⁻¹ • (x + y + C x y)

/-- Both bracketings must be defined, including their two intermediate results. -/
def Defined (C : Cross F) (D : Form F) (x y z : V F) : Prop :=
  1 + D x y ≠ 0 ∧ 1 + D y z ≠ 0 ∧
  1 + D (product C D x y) z ≠ 0 ∧ 1 + D x (product C D y z) ≠ 0

def Assoc (C : Cross F) (D : Form F) : Prop :=
  ∀ x y z, Defined C D x y z →
    product C D (product C D x y) z = product C D x (product C D y z)

/-- A smaller family of tests in which the first two vectors are opposites. -/
def Cancels (C : Cross F) (D : Form F) : Prop :=
  ∀ x z, Defined C D x (-x) z →
    product C D (product C D x (-x)) z = product C D x (product C D (-x) z)

theorem Assoc.cancels {C : Cross F} {D : Form F} (h : Assoc C D) :
    Cancels C D := fun x z => h x (-x) z

end AnchorProducts
