import AnchorProducts.Matrix

/-! The two coordinate conventions of the anchor-product questions. -/

namespace AnchorProducts

open Matrix

variable {F : Type} [Field F]

/-- `true` selects the Minkowski convention and reverses the first cross component. -/
private def axes (m : Bool) : Matrix (Fin 3) (Fin 3) F :=
  !![if m then -1 else 1, 0, 0; 0, 1, 0; 0, 0, 1]

def metric (m : Bool) : Form F := matForm (axes m)

def wedge (m : Bool) : Cross F := matCross (axes m)

theorem metric_apply (m : Bool) (x y : V F) :
    metric m x y = x 0 * y 0 + (if m then -1 else 1) * (x 1 * y 1 + x 2 * y 2) := by
  cases m <;> simp [metric, matForm_apply, axes, adjugate_fin_three, mulVec, dotProduct,
    Fin.sum_univ_succ, vecHead, vecTail]
  ring

theorem wedge_apply (m : Bool) (x y : V F) :
    wedge m x y = ![(if m then -1 else 1) * (x 1 * y 2 - x 2 * y 1),
      x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := by
  funext i
  fin_cases i <;> simp [wedge, matCross_apply, axes, cross_apply, mulVec, dotProduct,
    Fin.sum_univ_succ]

theorem scalar_laws (m : Bool) : Laws (F := F) (wedge m) (metric m) := by
  apply matrix_laws
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · cases m <;> simp [axes, det_fin_three]

end AnchorProducts
