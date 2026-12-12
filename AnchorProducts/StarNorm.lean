import AnchorProducts.Star

namespace AnchorProducts

variable {F : Type} [Field F]

/-- The quadrance identity for the scalar product, including both metric
signatures. The identity also holds for Lean's totalized division at zero. -/
theorem star_norm (m : Bool) (γ δ : F) (x y : V F) :
    metric m (star m γ δ x y) (star m γ δ x y) =
      (metric m x x + metric m y y + 2 * metric m x y +
        γ ^ 2 * (metric m x x * metric m y y - metric m x y ^ 2)) /
        (1 + δ * metric m x y) ^ 2 := by
  have L := scalar_laws (F := F) m
  have hx : metric m x (wedge m x y) = 0 := L.perp x y
  have hy : metric m y (wedge m x y) = 0 := by
    rw [L.skew x y, map_neg, L.perp, neg_zero]
  have hw : metric m (wedge m x y) (wedge m x y) =
      metric m x x * metric m y y - metric m x y ^ 2 := by
    rw [L.cyclic, L.triple, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, L.symm y x]
    ring
  simp only [star, product, map_smul, LinearMap.smul_apply, map_add,
    LinearMap.add_apply, smul_eq_mul, L.symm y x, L.symm (wedge m x y) x,
    L.symm (wedge m x y) y, hx, hy, hw, div_eq_mul_inv, ← inv_pow]
  ring

end AnchorProducts
