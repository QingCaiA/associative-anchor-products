import AnchorProducts.Problems
import AnchorProducts.ChartNecessity
import AnchorProducts.ChartThree

/-! Entry point for the proof. The scalar questions and their bilinear
extension are imported above. The strict-chart variant is assembled below. -/

namespace AnchorProducts

variable {F : Type} [Field F] [NeZero (2 : F)]

private theorem three_values (h : Nat.card F = 3) (w : F) :
    w = 0 ∨ w = 1 ∨ w = -1 := by
  classical
  haveI : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  letI : Fintype F := Fintype.ofFinite F
  have h1 : (1 : F) ≠ -1 := by
    intro he
    apply NeZero.ne (2 : F)
    linear_combination he
  by_contra! hw
  have c : ({w, 0, 1, -1} : Finset F).card = 4 := by
    simp [hw.1, hw.2.1, hw.2.2, h1]
  have bound := Finset.card_le_univ ({w, 0, 1, -1} : Finset F)
  rw [c, ← Nat.card_eq_fintype_card, h] at bound
  omega

/-- If all seven values must stay in the chart, a second parameter is
possible over the three-element field. This is separate from Problems 80 and 90. -/
theorem chart_classification (m : Bool) (γ δ : F) (hg : γ ≠ 0) :
    ChartAssoc m γ δ ↔ δ = -(γ ^ 2) ∨ (Nat.card F = 3 ∧ δ = 1) := by
  refine ⟨chart_necessary m γ δ hg, ?_⟩
  rintro (rfl | ⟨hc, rfl⟩)
  · intro x y z _ _ _ h₁ h₂ h₃ h₄ _ _ _ _
    exact scalar_sufficient m γ x y z ⟨h₁, h₂, h₃, h₄⟩
  · exact chart_three m γ hg (three_values hc)

end AnchorProducts
