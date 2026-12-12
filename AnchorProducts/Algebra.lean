import AnchorProducts.Basic

/-! Cleared fractions. These identities are valid without any cardinality hypothesis. -/

namespace AnchorProducts
variable {F : Type} [Field F] {C : Cross F} {B : Form F}

theorem Laws.skew (L : Laws C B) (x y : V F) : C x y = -C y x := by
  have h := L.alt (x + y)
  simp only [map_add, LinearMap.add_apply, L.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem Laws.perp (L : Laws C B) (x y : V F) : B x (C x y) = 0 := by
  rw [← L.cyclic, L.alt, map_zero, LinearMap.zero_apply]

private theorem normalize (a b : F) (ha : a ≠ 0) (u v w : V F) :
    (1 + a⁻¹ * b)⁻¹ • (a⁻¹ • u + v + a⁻¹ • w) =
      (a + b)⁻¹ • (u + a • v + w) := by
  have t : 1 + a⁻¹ * b = a⁻¹ * (a + b) := by rw [mul_add, inv_mul_cancel₀ ha]
  rw [t, mul_inv_rev, inv_inv, mul_smul, smul_add a, smul_add a,
    smul_inv_smul₀ ha, smul_inv_smul₀ ha]

theorem left_fraction (C : Cross F) (D : Form F) (x y z : V F) (h : 1 + D x y ≠ 0) :
    product C D (product C D x y) z =
      (1 + D x y + D (x + y + C x y) z)⁻¹ •
        (x + y + C x y + (1 + D x y) • z + C (x + y + C x y) z) := by
  simp only [product, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact normalize _ _ h _ _ _

theorem right_fraction (C : Cross F) (D : Form F) (x y z : V F) (h : 1 + D y z ≠ 0) :
    product C D x (product C D y z) =
      (1 + D y z + D x (y + z + C y z))⁻¹ •
        ((1 + D y z) • x + (y + z + C y z) + C x (y + z + C y z)) := by
  simp only [product, map_smul, smul_eq_mul]
  rw [add_comm x, normalize _ _ h, add_comm (y + z + C y z)]

/-- Sufficiency of the negative companion form. -/
theorem Laws.assoc (L : Laws C B) : Assoc C (-B) := by
  intro x y z h
  rw [left_fraction _ _ _ _ _ h.1, right_fraction _ _ _ _ _ h.2.1]
  have hleft : C (C x y) z = B x z • y - B y z • x := by
    rw [L.skew (C x y), L.triple, L.symm z y, L.symm z x, neg_sub]
  congr 1
  · congr 1
    simp only [LinearMap.neg_apply, map_add, LinearMap.add_apply, L.cyclic]
    ring
  · simp only [LinearMap.neg_apply, map_add, LinearMap.add_apply, hleft, L.triple]
    module

theorem Laws.neg_product (L : Laws C B) (D : Form F) (x : V F) :
    product C D x (-x) = 0 := by
  simp [product, L.alt]

theorem zero_product (C : Cross F) (D : Form F) (z : V F) :
    product C D 0 z = z := by simp [product]

/-- Actual denominator of the outer operation, with only the inner right denominator cleared. -/
theorem neg_den (C : Cross F) (D : Form F) (x z : V F) (h : 1 - D x z ≠ 0) :
    1 + D x (product C D (-x) z) =
      (1 - D x x - D x (C x z)) / (1 - D x z) := by
  simp only [product, map_neg, LinearMap.neg_apply, map_add, map_smul, smul_eq_mul,
    ← sub_eq_add_neg]
  field_simp
  ring

/-- Formula for the right bracketing of (x, -x, z). -/
theorem Laws.neg_fraction (L : Laws C B) (D : Form F) (x z : V F)
    (h : 1 - D x z ≠ 0) :
    product C D x (product C D (-x) z) =
      (1 - D x x - D x (C x z))⁻¹ •
        ((1 + B x x) • z - (D x z + B x z) • x) := by
  rw [right_fraction C D x (-x) z (by simpa [sub_eq_add_neg] using h)]
  congr 1
  · congr 1
    simp only [map_neg, LinearMap.neg_apply, map_add]
    ring
  · simp only [map_neg, LinearMap.neg_apply, map_add, L.alt, L.triple]
    module

end AnchorProducts
