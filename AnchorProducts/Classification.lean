import AnchorProducts.Algebra
import AnchorProducts.Rows
import AnchorProducts.Matrix

/-! Converse via inverse pairs. The argument uses no infinitude hypothesis. -/

namespace AnchorProducts

variable {F : Type} [Field F] {C : Cross F} {B D : Form F}

private theorem along_line (x z : V F) (hx : x ≠ 0)
    (hz : ∀ t : F, z ≠ t • x) (a b : F) (e : a • z = b • x) : b = 0 := by
  by_cases ha : a = 0
  · rw [ha, zero_smul] at e
    exact (smul_eq_zero.mp e.symm).resolve_right hx
  exact (hz (a⁻¹ * b) (by rw [mul_smul, ← e, inv_smul_smul₀ ha])).elim

private theorem test_direction (L : Laws C B) (tests : Cancels C D)
    (x : V F) (hx : x ≠ 0) (hd : 1 - D x x ≠ 0)
    (z : V F) (hz : ∀ t : F, z ≠ t • x)
    (hf : 1 - D x z ≠ 0) (hh : 1 - D x x - D x (C x z) ≠ 0) :
    D x z + B x z = 0 := by
  have h : Defined C D x (-x) z := by
    refine ⟨by simpa [sub_eq_add_neg] using hd, by simpa [sub_eq_add_neg] using hf, ?_, ?_⟩
    · rw [L.neg_product]
      simp
    · rw [neg_den C D x z hf]
      exact div_ne_zero hh hf
  have e := tests x z h
  rw [L.neg_product, zero_product, L.neg_fraction D x z hf] at e
  have hmul := congrArg (fun v : V F => (1 - D x x - D x (C x z)) • v) e
  dsimp only at hmul
  rw [smul_inv_smul₀ hh] at hmul
  apply along_line x z hx hz (1 + B x x - (1 - D x x - D x (C x z)))
  rw [sub_smul, hmul, sub_sub_cancel]

variable [NeZero (2 : F)]

private theorem either_sign (a b : F) (ha : a ≠ 0) : a - b ≠ 0 ∨ a - -b ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero (NeZero.ne (2 : F)) ha)
  linear_combination h.1 + h.2

private theorem inverse_row (L : Laws C B) (tests : Cancels C D) (x : V F)
    (hd : 1 - D x x ≠ 0) : ∀ z, D x z = - B x z := by
  by_cases hx : x = 0
  · subst x
    simp
  let f := D x
  let h := (D x).comp (C x)
  let E := D x + B x
  have onKer (z : V F) (hz : ∀ t : F, z ≠ t • x)
      (hk : f z = 0 ∨ h z = 0) : E z = 0 := by
    have ok : (1 - D x z ≠ 0 ∧ 1 - D x x - D x (C x z) ≠ 0) ∨
              (1 - D x (-z) ≠ 0 ∧ 1 - D x x - D x (C x (-z)) ≠ 0) := by
      change D x z = 0 ∨ D x (C x z) = 0 at hk
      simp only [map_neg]
      rcases hk with a | a
      · rw [a, neg_zero, sub_zero]
        exact (either_sign _ (D x (C x z)) hd).imp (And.intro one_ne_zero) (And.intro one_ne_zero)
      · rw [a, neg_zero, sub_zero]
        exact (either_sign _ (D x z) one_ne_zero).imp (fun ha => ⟨ha, hd⟩) (fun ha => ⟨ha, hd⟩)
    rcases ok with a | a
    · exact test_direction L tests x hx hd z hz a.1 a.2
    · have hz' : ∀ t : F, -z ≠ t • x := by
        intro t ht
        apply hz (-t)
        rw [neg_smul, ← ht, neg_neg]
      have he : E (-z) = 0 := test_direction L tests x hx hd (-z) hz' a.1 a.2
      simpa using he
  have ef := kernel_vanish x f E (fun z hf hz => onKer z hz (Or.inl hf))
  have eh := kernel_vanish x h E (fun z hh hz => onKer z hz (Or.inr hh))
  intro p
  apply eq_neg_of_add_eq_zero_left
  change E p = 0
  by_contra bad
  -- If E is nonzero at p, the vector w = C(x,p) has f(w) nonzero and B(x,w) zero.
  let w := C x p
  have hw : D x w ≠ 0 := fun e => bad (eh p e)
  apply hx
  apply L.nondeg x
  intro z
  have e := ef (D x w • z - D x z • w) (by
    simp only [f, map_sub, map_smul, smul_eq_mul, mul_comm (D x w), sub_self])
  have bw : B x w = 0 := L.perp x p
  simp only [E, LinearMap.add_apply, map_sub, map_smul, smul_eq_mul, bw] at e
  apply (mul_eq_zero.mp (show D x w * B x z = 0 by linear_combination e)).resolve_left hw

/-- Cancellation on the common domain determines the entire bilinear denominator. -/
theorem Laws.cancels_iff (L : Laws C B) : Cancels C D ↔ D = -B := by
  constructor
  · intro ht
    exact rows_eq B D L.symm L.nondeg (inverse_row L ht)
  · rintro rfl
    exact L.assoc.cancels

theorem Laws.assoc_iff (L : Laws C B) : Assoc C D ↔ D = -B :=
  ⟨fun ht => L.cancels_iff.mp ht.cancels, fun e => e.symm ▸ L.assoc⟩

/-- General classification, with no symmetry requirement on the denominator D. -/
theorem matrix_classification (A : Matrix (Fin 3) (Fin 3) F) (hs : A.IsSymm)
    (hd : A.det ≠ 0) (D : Form F) :
    (Assoc (matCross A) D ↔ D = -matForm A) ∧
    (Cancels (matCross A) D ↔ D = -matForm A) :=
  ⟨(matrix_laws A hs hd).assoc_iff, (matrix_laws A hs hd).cancels_iff⟩

end AnchorProducts
