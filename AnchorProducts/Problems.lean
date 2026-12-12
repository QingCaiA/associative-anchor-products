import AnchorProducts.Scalar
import AnchorProducts.Classification

/-! The two questions from Wildberger's preprints, on the common domain.
The scalar equivalence even allows γ = 0. -/

namespace AnchorProducts

variable {F : Type} [Field F]

/-- Restrict just the three initial vectors to the Cayley chart. -/
def InputAssoc (m : Bool) (γ δ : F) : Prop :=
  ∀ x y z : V F, InChart m x → InChart m y → InChart m z →
    Defined (γ • wedge m) (δ • metric m) x y z →
    star m γ δ (star m γ δ x y) z = star m γ δ x (star m γ δ y z)

theorem scalar_sufficient (m : Bool) (γ : F) :
    Assoc (F := F) (γ • wedge m) ((-(γ ^ 2)) • metric m) := by
  intro x y z h
  change star m γ (-(γ ^ 2)) (star m γ (-(γ ^ 2)) x y) z =
    star m γ (-(γ ^ 2)) x (star m γ (-(γ ^ 2)) y z)
  apply sub_eq_zero.mp
  rw [star_difference m γ _ x y z h.1 h.2.1, neg_add_cancel, zero_smul, smul_zero]

variable [NeZero (2 : F)]

/-- The witness uses the second coordinate of z, with the third coordinate
added only for Minkowski space. Thus all three input caps exist, even in F₃. -/
theorem input_necessary (m : Bool) (γ δ : F) (ha : InputAssoc m γ δ) :
    δ = -(γ ^ 2) := by
  obtain ⟨s, hs, hd⟩ : ∃ s : F, (s = 1 ∨ s = -1) ∧ 1 + δ * s ≠ 0 := by
    by_cases h : 1 + δ * 1 = 0
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro h'
      apply NeZero.ne (2 : F)
      linear_combination h + h'
    exact ⟨1, Or.inl rfl, h⟩
  let x : V F := ![1, 0, 0]
  let y : V F := ![s, 0, 0]
  let z : V F := ![0, 1, if m then 1 else 0]
  have h2 : (1 : F) + 1 ≠ 0 := by rw [one_add_one_eq_two]; exact NeZero.ne 2
  have ix : InChart m x := by simpa [InChart, metric_apply, x] using h2
  have iy : InChart m y := by
    rcases hs with h | h <;> simpa [InChart, metric_apply, y, h] using h2
  have iz : InChart m z := by
    cases m
    · simpa [InChart, metric_apply, z] using h2
    · simp [InChart, metric_apply, z]
  have xy : metric m x y = s := by simp [metric_apply, x, y]
  have yz : metric m y z = 0 := by simp [metric_apply, y, z]
  have xz : metric m x z = 0 := by simp [metric_apply, x, z]
  have wz : wedge m x y = 0 := by
    funext i
    fin_cases i <;> simp [wedge_apply, x, y]
  have cy : metric m x (wedge m y z) = 0 := by
    rw [← (scalar_laws m).cyclic, wz, map_zero, LinearMap.zero_apply]
  have defined : Defined (γ • wedge m) (δ • metric m) x y z := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [LinearMap.smul_apply, smul_eq_mul, xy] using hd
    · simp [yz]
    · simp [product, map_add, map_smul, wz, yz, xz]
    · simpa [product, map_add, map_smul, yz, xy, xz, cy] using hd
  have eq := ha x y z ix iy iz defined
  have dif := star_difference m γ δ x y z defined.1 defined.2.1
  rw [eq, sub_self, xy, yz, xz, wz, map_zero, LinearMap.zero_apply] at dif
  have value : (1 + δ * s)⁻¹ * ((δ + γ ^ 2) * s) = 0 := by
    simpa [z] using (congrFun dif.symm 1)
  have sn : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp ((mul_eq_zero.mp value).resolve_left (inv_ne_zero hd))).resolve_right sn)

theorem input_classification (m : Bool) (γ δ : F) :
    InputAssoc m γ δ ↔ δ = -(γ ^ 2) := by
  refine ⟨input_necessary m γ δ, ?_⟩
  rintro rfl x y z _ _ _ h
  exact scalar_sufficient m γ x y z h

/-- Both vector geometries, allowing precisely the triples with four valid divisions. -/
theorem scalar_classification (m : Bool) (γ δ : F) :
    Assoc (F := F) (γ • wedge m) (δ • metric m) ↔ δ = -(γ ^ 2) := by
  constructor
  · intro ha
    exact input_necessary m γ δ (fun x y z _ _ _ => ha x y z)
  · rintro rfl
    exact scalar_sufficient m γ

/-- Wildberger, arXiv:2612.14416v1, §13.4, Problem 80 (Euclidean). -/
theorem problem80 (γ δ : F) :
    Assoc (F := F) (γ • wedge false) (δ • metric false) ↔ δ = -(γ ^ 2) :=
  scalar_classification false γ δ

/-- Wildberger, arXiv:2612.14430v1, §13.3, Problem 90 (Minkowski). -/
theorem problem90 (γ δ : F) :
    Assoc (F := F) (γ • wedge true) (δ • metric true) ↔ δ = -(γ ^ 2) :=
  scalar_classification true γ δ

/-- Arbitrary bilinear denominators with the original two numerators. -/
theorem bilinear_classification (m : Bool) (γ : F) (hg : γ ≠ 0) (D : Form F) :
    Assoc (γ • wedge m) D ↔ D = -((γ ^ 2) • metric m) :=
  (scaled_laws m γ hg).assoc_iff

end AnchorProducts
