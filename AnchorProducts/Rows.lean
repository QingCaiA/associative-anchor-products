import AnchorProducts.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

namespace AnchorProducts

variable {F : Type} [Field F]

/-- Two homogeneous linear equations on three coordinates have a nonzero solution. -/
private lemma joint_kernel (f g : V F →ₗ[F] F) :
    ∃ z, f z = 0 ∧ g z = 0 ∧ z ≠ 0 := by
  by_contra! no
  let T : V F →ₗ[F] F × F := f.prod g
  have inj : Function.Injective T := by
    intro x y hxy
    have h : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (no (x - y) (congrArg Prod.fst h) (congrArg Prod.snd h))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp [V, Module.finrank_pi, Module.finrank_prod] at dim

/-- Removing a line from a plane leaves enough vectors to test a linear form. -/
lemma kernel_vanish (x : V F) (f E : V F →ₗ[F] F)
    (he : ∀ z, f z = 0 → (∀ t : F, z ≠ t • x) → E z = 0) :
    ∀ z, f z = 0 → E z = 0 := by
  intro z hz
  by_contra hn
  have hex : ∃ t : F, z = t • x := by
    by_contra! h
    exact hn (he z hz h)
  obtain ⟨t, ht⟩ := hex
  have hx : E x ≠ 0 := by
    intro h
    exact hn (by rw [ht, map_smul, h, smul_zero])
  obtain ⟨y, fy, ey, ny⟩ := joint_kernel f E
  have off : ∀ s : F, z + y ≠ s • x := by
    intro s hs
    have hy : y = (s - t) • x := by
      rw [sub_smul, ← ht, ← hs, add_sub_cancel_left]
    have h0 : s - t = 0 := by
      rw [hy, map_smul, smul_eq_mul] at ey
      exact (mul_eq_zero.mp ey).resolve_right hx
    exact ny (by rw [hy, h0, zero_smul])
  have h := he (z + y) (by rw [map_add, hz, fy, add_zero]) off
  rw [map_add, ey, add_zero] at h
  exact hn h

variable [NeZero (2 : F)]

/-- If the rows agree up to sign wherever the inverse-pair test is defined,
they agree up to sign everywhere. The argument also works over the field of
three elements, where rescaling a nonzero vector cannot change its norm. -/
theorem rows_eq (B D : Form F) (hs : ∀ x y, B x y = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (row : ∀ x, 1 - D x x ≠ 0 → ∀ z, D x z = - B x z) :
    D = -B := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro y
  change D u y = - B u y
  by_contra bad
  -- Any disagreement produces a nonzero functional f. Outside its kernel
  -- the quadratic function of D must be identically one.
  let f : V F →ₗ[F] F := D.flip y + B.flip y
  have fu : f u ≠ 0 := by
    change D u y + B u y ≠ 0
    exact fun e => bad (eq_neg_of_add_eq_zero_left e)
  have outside (v : V F) (hv : f v ≠ 0) : D v v = 1 := by
    by_contra h
    apply hv
    change D v y + B v y = 0
    rw [row v (sub_ne_zero.mpr (Ne.symm h)) y, neg_add_cancel]
  -- Adding and subtracting a kernel vector recovers its quadratic value.
  have dz (v : V F) (hv : f v = 0) : D v v = 0 := by
    have hp := outside (u + v) (by rw [map_add, hv, add_zero]; exact fu)
    have hm := outside (u - v) (by rw [map_sub, hv, sub_zero]; exact fu)
    have h2 : (2 : F) * D v v = 0 := by
      calc
        _ = D (u + v) (u + v) + D (u - v) (u - v) - 2 * D u u := by
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
          ring
        _ = 0 := by rw [hp, hm, outside u fu]; ring
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))
  have bz (v : V F) (hv : f v = 0) : B v v = 0 := by
    have h := row v (by rw [dz v hv, sub_zero]; exact one_ne_zero) v
    rw [dz v hv] at h
    exact neg_eq_zero.mp h.symm
  -- Polarization would make the entire plane totally isotropic.
  have plane (v w : V F) (hv : f v = 0) (hw : f w = 0) : B v w = 0 := by
    have hp := bz (v + w) (by rw [map_add, hv, hw, add_zero])
    have h2 : (2 : F) * B v w = 0 := by
      calc
        _ = B (v + w) (v + w) - B v v - B w w := by
          simp only [map_add, LinearMap.add_apply, hs w v]
          ring
        _ = 0 := by rw [hp, bz v hv, bz w hw, sub_zero, sub_zero]
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))
  -- A nonzero vector in the plane also orthogonal to u would then lie
  -- in the radical of B, contradicting nondegeneracy.
  obtain ⟨x, fx, bx, nx⟩ := joint_kernel f (B u)
  apply nx
  apply hn x
  intro z
  have h := plane x (f u • z - f z • u) fx (by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  rw [map_sub, map_smul, map_smul, hs x u, bx, smul_zero, sub_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left fu

end AnchorProducts
