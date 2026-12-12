import AnchorProducts.Geometry
import AnchorProducts.Algebra

/-! Wildberger's scalar family in the two signatures. -/

namespace AnchorProducts

variable {F : Type} [Field F]

/-- False selects Euclidean space and true selects Minkowski space. -/
def star (m : Bool) (γ δ : F) (x y : V F) : V F :=
  product (γ • wedge m) (δ • metric m) x y

def InChart (m : Bool) (x : V F) : Prop := 1 + metric m x x ≠ 0

/-- Additional variant requiring the three inputs, both intermediate values
and both final values to remain in the Cayley chart. -/
def ChartAssoc (m : Bool) (γ δ : F) : Prop :=
  ∀ x y z : V F, InChart m x → InChart m y → InChart m z →
    1 + δ * metric m x y ≠ 0 → 1 + δ * metric m y z ≠ 0 →
    1 + δ * metric m (star m γ δ x y) z ≠ 0 →
    1 + δ * metric m x (star m γ δ y z) ≠ 0 →
    InChart m (star m γ δ x y) → InChart m (star m γ δ y z) →
    InChart m (star m γ δ (star m γ δ x y) z) →
    InChart m (star m γ δ x (star m γ δ y z)) →
    star m γ δ (star m γ δ x y) z = star m γ δ x (star m γ δ y z)

theorem star_neg (m : Bool) (γ δ : F) (x : V F) : star m γ δ x (-x) = 0 := by
  simp [star, product, (scalar_laws m).alt]

theorem star_zero_left (m : Bool) (γ δ : F) (x : V F) : star m γ δ 0 x = x :=
  zero_product _ _ _

theorem star_zero_right (m : Bool) (γ δ : F) (x : V F) : star m γ δ x 0 = x := by
  simp [star, product]

end AnchorProducts
