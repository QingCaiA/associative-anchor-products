import AnchorProducts.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! The vector and scalar triple product laws for a symmetric numerator matrix. -/

namespace AnchorProducts

open Matrix

variable {F : Type} [Field F]

/-- Apply the numerator matrix to the coordinate cross product. -/
def matCross (A : Matrix (Fin 3) (Fin 3) F) : Cross F := by
  apply LinearMap.mk₂ F (fun x y : V F => A *ᵥ (x ×₃ y))
  · intros
    simp only [map_add, LinearMap.add_apply, mulVec_add]
  · intros
    simp only [map_smul, LinearMap.smul_apply, mulVec_smul]
  · intros
    simp only [map_add, mulVec_add]
  · intros
    simp only [map_smul, mulVec_smul]

/-- The companion bilinear form is given by the adjugate of the numerator matrix. -/
def matForm (A : Matrix (Fin 3) (Fin 3) F) : Form F := by
  apply LinearMap.mk₂ F (fun x y : V F => x ⬝ᵥ (A.adjugate *ᵥ y))
  · intros
    exact add_dotProduct _ _ _
  · intros
    exact smul_dotProduct _ _ _
  · intros
    rw [mulVec_add, dotProduct_add]
  · intros
    rw [mulVec_smul, dotProduct_smul]

theorem matCross_apply (A : Matrix (Fin 3) (Fin 3) F) (x y : V F) :
    matCross A x y = A *ᵥ (x ×₃ y) := rfl

theorem matForm_apply (A : Matrix (Fin 3) (Fin 3) F) (x y : V F) :
    matForm A x y = x ⬝ᵥ (A.adjugate *ᵥ y) := rfl

/-- This polynomial identity also works for singular, nonsymmetric matrices. -/
private theorem cross_adjugate (A : Matrix (Fin 3) (Fin 3) F) (x w : V F) :
    A *ᵥ (x ×₃ (Aᵀ *ᵥ w)) = (x ᵥ* A.adjugate) ×₃ w := by
  funext i
  fin_cases i <;>
    simp [cross_apply, mulVec, vecMul, dotProduct, Fin.sum_univ_succ, adjugate_fin_three,
      vecHead, vecTail] <;>
    ring

private theorem coord_triple (x y z : V F) :
    x ×₃ (y ×₃ z) = (x ⬝ᵥ z) • y - (x ⬝ᵥ y) • z := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_succ] <;> ring

theorem matrix_laws (A : Matrix (Fin 3) (Fin 3) F) (hs : A.IsSymm) (hd : A.det ≠ 0) :
    Laws (matCross A) (matForm A) := by
  have ht : Aᵀ = A := hs
  have hsymm : ∀ x y, matForm A x y = matForm A y x := by
    intro x y
    rw [matForm_apply, matForm_apply, dotProduct_mulVec, ← mulVec_transpose,
      adjugate_transpose, ht, dotProduct_comm]
  refine ⟨hsymm, ?_, ?_, ?_, ?_⟩
  · intro x hx
    funext i
    have hi := hx (A *ᵥ Pi.single i 1)
    rw [matForm_apply, mulVec_mulVec, adjugate_mul, smul_mulVec_assoc, one_mulVec,
      dotProduct_smul, dotProduct_single_one, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hd
  · intro x
    rw [matCross_apply, cross_self, mulVec_zero]
  · intro x y z
    rw [hsymm (matCross A x y) z]
    simp only [matForm_apply, matCross_apply, mulVec_mulVec, adjugate_mul,
      smul_mulVec_assoc, one_mulVec, dotProduct_smul, triple_product_permutation z x y]
  · intro x y z
    have h := cross_adjugate A x (y ×₃ z)
    rw [ht, coord_triple] at h
    simp only [matCross_apply, matForm_apply, dotProduct_mulVec]
    exact h

end AnchorProducts
