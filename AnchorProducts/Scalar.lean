import AnchorProducts.StarNorm

namespace AnchorProducts

variable {F : Type} [Field F]

/-- Scaling a nonzero cross product coefficient rescales its companion
bilinear form by the square of that coefficient. -/
theorem scaled_laws (m : Bool) (γ : F) (hg : γ ≠ 0) :
    Laws (F := F) (γ • wedge m) ((γ ^ 2) • metric m) := by
  have L := scalar_laws (F := F) m
  constructor
  · intro x y
    simp only [LinearMap.smul_apply, L.symm x y]
  · intro x hx
    apply L.nondeg x
    intro y
    exact (mul_eq_zero.mp (show γ ^ 2 * metric m x y = 0 from hx y)).resolve_left
      (pow_ne_zero 2 hg)
  · intro x
    simp [L.alt]
  · intro x y z
    simp only [LinearMap.smul_apply, map_smul, L.cyclic]
  · intro x y z
    simp only [LinearMap.smul_apply, map_smul, L.triple, smul_eq_mul]
    module

theorem star_den (m : Bool) (γ δ : F) (x y : V F) (h : 1 - δ * metric m x y ≠ 0) :
    1 + δ * metric m x (star m γ δ (-x) y) =
      (1 - δ * metric m x x) / (1 - δ * metric m x y) := by
  have L := scalar_laws (F := F) m
  have e := neg_den (γ • wedge m) (δ • metric m) x y h
  simpa only [star, LinearMap.smul_apply, map_smul, smul_eq_mul, L.perp, mul_zero,
    sub_zero] using e

theorem star_cancel (m : Bool) (γ δ : F) (x y : V F) (h : 1 - δ * metric m x y ≠ 0) :
    star m γ δ x (star m γ δ (-x) y) =
      (1 - δ * metric m x x)⁻¹ •
        ((1 + γ ^ 2 * metric m x x) • y - ((δ + γ ^ 2) * metric m x y) • x) := by
  have L := scalar_laws (F := F) m
  unfold star
  rw [right_fraction _ _ x (-x) y (by
    simpa only [LinearMap.smul_apply, map_neg, LinearMap.neg_apply, smul_eq_mul,
      mul_neg, sub_eq_add_neg] using h)]
  congr 1
  · congr 1
    simp only [LinearMap.smul_apply, map_neg, LinearMap.neg_apply, map_add, map_smul,
      smul_eq_mul, L.perp]
    ring
  · simp only [LinearMap.smul_apply, map_neg, LinearMap.neg_apply, map_add, map_smul,
      smul_eq_mul, L.alt, L.triple]
    module

/-- Cleared associator identity. Only the two inner denominators are needed
for the identity itself. It specializes to the original comparison domain. -/
theorem star_difference (m : Bool) (γ δ : F) (x y z : V F)
    (hxy : 1 + δ * metric m x y ≠ 0) (hyz : 1 + δ * metric m y z ≠ 0) :
    star m γ δ (star m γ δ x y) z - star m γ δ x (star m γ δ y z) =
      (1 + δ * (metric m x y + metric m y z + metric m x z +
        γ * metric m (wedge m x y) z))⁻¹ •
        ((δ + γ ^ 2) • (metric m x y • z - metric m y z • x)) := by
  have L := scalar_laws (F := F) m
  have hleft : wedge m (wedge m x y) z = metric m x z • y - metric m y z • x := by
    rw [L.skew (wedge m x y), L.triple, L.symm z y, L.symm z x, neg_sub]
  let denom := 1 + δ * (metric m x y + metric m y z + metric m x z +
        γ * metric m (wedge m x y) z)
  have dl : 1 + (δ • metric m) x y + (δ • metric m) (x + y + (γ • wedge m) x y) z =
      denom := by
    simp only [denom, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul,
      smul_eq_mul]
    ring
  have dr : 1 + (δ • metric m) y z + (δ • metric m) x (y + z + (γ • wedge m) y z) =
      denom := by
    simp only [denom, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul,
      smul_eq_mul, L.cyclic]
    ring
  unfold star
  rw [left_fraction _ _ x y z hxy, right_fraction _ _ x y z hyz, dl, dr, ← smul_sub]
  congr 1
  simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    hleft, L.triple]
  module

theorem star_assoc_of_balance (m : Bool) (γ δ : F) (x y z : V F)
    (hxy : 1 + δ * metric m x y ≠ 0) (hyz : 1 + δ * metric m y z ≠ 0)
    (hb : metric m x y • z = metric m y z • x) :
    star m γ δ (star m γ δ x y) z = star m γ δ x (star m γ δ y z) := by
  apply sub_eq_zero.mp
  rw [star_difference m γ δ x y z hxy hyz, hb, sub_self, smul_zero, smul_zero]

end AnchorProducts
