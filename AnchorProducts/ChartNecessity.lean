import AnchorProducts.Scalar

/-!
Necessity when all inputs, intermediate products and final products are required
to lie in the cap chart. We split by representability of -1 as a sum of two
squares, so no infinitude assumption or finite-field counting theorem is needed.
-/

namespace AnchorProducts

variable {F : Type} [Field F] [NeZero (2 : F)]

private lemma one_ne_minus : (1 : F) ≠ -1 := by
  intro h
  apply NeZero.ne (2 : F)
  linear_combination h

private lemma card_of_three_values (h : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) :
    Nat.card F = 3 := by
  let f : Fin 3 → F := ![0, 1, -1]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hn : (1 : F) ≠ -1 := one_ne_minus
      fin_cases i <;> fin_cases j <;> simp [f, hn, hn.symm] at hij ⊢
    · intro y
      rcases h y with hy | hy | hy
      · exact ⟨0, hy.symm⟩
      · exact ⟨1, hy.symm⟩
      · exact ⟨2, hy.symm⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f hf)).symm

private lemma avoid_three (h : ¬ ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1)
    (a b c : F) : ∃ r : F, r ≠ a ∧ r ≠ b ∧ r ≠ c := by
  classical
  push_neg at h
  obtain ⟨w, hw0, hw1, hwn⟩ := h
  by_contra! no
  have sub : ({w, 0, 1, -1} : Finset F) ⊆ {a, b, c} := by
    intro r _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hr : r = a
    · exact Or.inl hr
    by_cases hs : r = b
    · exact Or.inr (Or.inl hs)
    exact Or.inr (Or.inr (no r hr hs))
  have hn : (1 : F) ≠ -1 := one_ne_minus
  have h₄ : ({w, 0, 1, -1} : Finset F).card = 4 := by
    simp [hw0, hw1, hwn, hn]
  have h₃ : ({a, b, c} : Finset F).card ≤ 3 := Finset.card_le_three
  have hbad := Finset.card_le_card sub
  omega

/- The three chart exclusions are affine in r. When δ = 0 a fixed choice of
t and r works even if the field has only three elements. -/
private lemma null_parameters (γ δ : F) (hg : γ ≠ 0)
    (hs : δ = 0 ∨ ¬ ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) :
    ∃ t r : F, t ≠ 0 ∧ 1 - δ * t ≠ 0 ∧ 1 + r ≠ 0 ∧
      1 + (r - 2*t - γ^2*t^2) / (1 - δ*t)^2 ≠ 0 ∧
      1 + (r - 2*(δ + γ^2)*t^2) ≠ 0 := by
  rcases hs with rfl | large
  · refine ⟨γ⁻¹, 0, inv_ne_zero hg, by simp, by simp, ?_, ?_⟩
    · have e : 1 + (0 - 2*γ⁻¹ - γ^2*(γ⁻¹)^2) / (1 - 0*γ⁻¹)^2 =
          -2*γ⁻¹ := by field_simp [hg]
      rw [e]
      exact mul_ne_zero (neg_ne_zero.mpr (NeZero.ne 2)) (inv_ne_zero hg)
    · have e : 1 + (0 - 2*(0 + γ^2)*(γ⁻¹)^2) = -1 := by field_simp [hg]; ring
      rw [e]
      exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨t, ht, hd⟩ : ∃ t : F, t ≠ 0 ∧ 1 - δ*t ≠ 0 := by
    by_cases h : δ = 1
    · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
      rw [h, one_mul, sub_neg_eq_add, one_add_one_eq_two]
      exact NeZero.ne 2
    exact ⟨1, one_ne_zero, by rw [mul_one]; exact sub_ne_zero.mpr (Ne.symm h)⟩
  obtain ⟨r, h₀, h₁, h₂⟩ := avoid_three large (-1)
    (2*t + γ^2*t^2 - (1 - δ*t)^2) (2*(δ + γ^2)*t^2 - 1)
  refine ⟨t, r, ht, hd, ?_, ?_, ?_⟩
  · intro h
    apply h₀
    linear_combination h
  · intro h
    apply h₁
    field_simp [hd] at h
    linear_combination h
  · intro h
    apply h₂
    linear_combination h

omit [NeZero (2 : F)] in
private lemma metric_symm_chart (m : Bool) (x y : V F) :
    metric m x y = metric m y x := by
  rw [metric_apply, metric_apply]
  ring

omit [NeZero (2 : F)] in
private lemma test_chart (m : Bool) (γ δ : F) (ha : ChartAssoc m γ δ)
    (x y : V F) (hx : InChart m x) (hy : InChart m y)
    (hd : 1 - δ * metric m x x ≠ 0) (he : 1 - δ * metric m x y ≠ 0)
    (hi : InChart m (star m γ δ (-x) y))
    (ho : InChart m (star m γ δ x (star m γ δ (-x) y))) :
    y = star m γ δ x (star m γ δ (-x) y) := by
  have hnx : InChart m (-x) := by simpa [InChart] using hx
  have h₁ : 1 + δ * metric m x (-x) ≠ 0 := by simpa [sub_eq_add_neg] using hd
  have h₂ : 1 + δ * metric m (-x) y ≠ 0 := by simpa [sub_eq_add_neg] using he
  specialize ha x (-x) y hx hnx hy h₁ h₂
  rw [star_neg, star_zero_left, star_den m γ δ x y he] at ha
  exact ha (by simp) (div_ne_zero hd he) (by simp [InChart]) hi hy ho

/- Given g(x,x) = 0 and g(x,z) = 1, translate t z by a multiple of x
to prescribe g(y,y) without changing g(x,y). -/
private lemma null_test (m : Bool) (γ δ : F) (hg : γ ≠ 0) (ha : ChartAssoc m γ δ)
    (hs : δ = 0 ∨ ¬ ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1)
    (x z : V F) (hx : metric m x x = 0) (hz : metric m x z = 1) :
    δ = -(γ ^ 2) := by
  obtain ⟨t, r, ht, he, h₀, h₁, h₂⟩ := null_parameters γ δ hg hs
  let c := (r - t^2 * metric m z z) / (2*t)
  let y := t • z + c • x
  have hxy : metric m x y = t := by simp [y, hx, hz]
  have hyx : metric m y x = t := (metric_symm_chart m y x).trans hxy
  have hzx : metric m z x = 1 := (metric_symm_chart m z x).trans hz
  have hyy : metric m y y = r := by
    simp only [y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hx, hz, hzx, c]
    field_simp [ht, NeZero.ne (2 : F)]
    ring
  have he' : 1 - δ * metric m x y ≠ 0 := by rwa [hxy]
  have hi : InChart m (star m γ δ (-x) y) := by
    rw [InChart, star_norm]
    simpa [hx, hxy, hyy, sub_eq_add_neg, mul_neg, neg_mul] using h₁
  have eval : star m γ δ x (star m γ δ (-x) y) = y - ((δ + γ^2)*t) • x := by
    rw [star_cancel m γ δ x y he']
    simp [hx, hxy]
  have ho : InChart m (star m γ δ x (star m γ δ (-x) y)) := by
    rw [eval, InChart]
    have eq : metric m (y - ((δ + γ^2)*t) • x) (y - ((δ + γ^2)*t) • x) =
        r - 2*(δ + γ^2)*t^2 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hx, hxy, hyx, hyy]
      ring
    rwa [eq]
  have h := test_chart m γ δ ha x y (by simp [InChart, hx])
    (by simpa [InChart, hyy] using h₀) (by simp [hx]) he' hi ho
  rw [eval] at h
  have nx : x ≠ 0 := by
    intro eq
    simp [eq] at hz
  have hzero : ((δ + γ^2)*t) • x = 0 := sub_eq_self.mp h.symm
  have e := (smul_eq_zero.mp hzero).resolve_right nx
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_right ht)

omit [NeZero (2 : F)] in
private lemma pick_scale (δ : F)
    (hs : δ = 0 ∨ ¬ ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) :
    ∃ a : F, a ≠ 0 ∧ 1 - δ*a^2 ≠ 0 := by
  by_cases h : δ = 1
  · subst δ
    have large := hs.resolve_left one_ne_zero
    push_neg at large
    obtain ⟨a, h₀, h₁, hn⟩ := large
    refine ⟨a, h₀, ?_⟩
    rw [one_mul, ← show (1 - a) * (1 + a) = 1 - a^2 by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₁.symm) (by
      intro he
      apply hn
      linear_combination he)
  exact ⟨1, one_ne_zero, by simpa using sub_ne_zero.mpr (Ne.symm h)⟩

/- In the remaining Euclidean case no square equals -1. Moreover
2 + a² + b² cannot vanish, by changing variables to (a ± b)/2. -/
private lemma euclidean_test (γ δ : F) (ha : ChartAssoc false γ δ)
    (hs : δ = 0 ∨ ¬ ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1)
    (ns : ¬ ∃ a b : F, a^2 + b^2 = -1) : δ = -(γ ^ 2) := by
  obtain ⟨a, na, hd⟩ := pick_scale δ hs
  have good (u : F) : 1 + u^2 ≠ 0 := by
    intro bad
    apply ns
    refine ⟨u, 0, ?_⟩
    linear_combination bad
  have safe : 2 + a^2 + (γ*a)^2 ≠ 0 := by
    intro bad
    apply ns
    refine ⟨(a + γ*a)/2, (a - γ*a)/2, ?_⟩
    field_simp [NeZero.ne (2 : F)]
    linear_combination 2 * bad
  let x : V F := ![a, 0, 0]
  let y : V F := ![0, 1, 0]
  have hxx : metric false x x = a^2 := by simp [metric_apply, x, sq]
  have hxy : metric false x y = 0 := by simp [metric_apply, x, y]
  have hyy : metric false y y = 1 := by simp [metric_apply, y]
  have hx : InChart false x := by rw [InChart, hxx]; exact good a
  have hy : InChart false y := by
    rw [InChart, hyy, one_add_one_eq_two]
    exact NeZero.ne 2
  have he : 1 - δ * metric false x y ≠ 0 := by simp [hxy]
  have hi : InChart false (star false γ δ (-x) y) := by
    rw [InChart, star_norm]
    simp [hxx, hxy, hyy]
    intro bad
    apply safe
    linear_combination bad
  let u := (1 - δ*a^2)⁻¹ * (1 + γ^2*a^2)
  have eval : star false γ δ x (star false γ δ (-x) y) = u • y := by
    rw [star_cancel false γ δ x y he]
    simp [hxx, hxy, u, mul_smul]
  have ho : InChart false (star false γ δ x (star false γ δ (-x) y)) := by
    rw [eval, InChart]
    simpa [hyy, sq] using good u
  have h := test_chart false γ δ ha x y hx hy (by rwa [hxx]) he hi ho
  rw [eval] at h
  have hu : (1 : F) = u := by simpa [y] using congrFun h 1
  dsimp [u] at hu
  field_simp [hd] at hu
  have hzero : (δ + γ^2) * a^2 = 0 := by linear_combination -hu
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 na))

private lemma outside_exception (m : Bool) (γ δ : F) (hg : γ ≠ 0)
    (ha : ChartAssoc m γ δ)
    (hs : δ = 0 ∨ ¬ ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) :
    δ = -(γ ^ 2) := by
  cases m with
  | true =>
    apply null_test true γ δ hg ha hs ![1, 1, 0] ![1, 0, 0] <;> simp [metric_apply]
  | false =>
    by_cases repr : ∃ a b : F, a^2 + b^2 = -1
    · obtain ⟨a, b, hab⟩ := repr
      apply null_test false γ δ hg ha hs ![a, b, 1] ![0, 0, 1]
      · simp [metric_apply]
        linear_combination hab
      · simp [metric_apply]
    exact euclidean_test γ δ ha hs repr

/-- In the chart-restricted variant, an exceptional parameter pair forces every
element of the field to be zero, one or minus one. -/
theorem chart_necessary_cases (m : Bool) (γ δ : F) (hg : γ ≠ 0)
    (ha : ChartAssoc m γ δ) :
    δ = -(γ ^ 2) ∨ (δ = 1 ∧ ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) := by
  by_cases h : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1
  · rcases h δ with hδ | hδ | hδ
    · exact Or.inl (outside_exception m γ δ hg ha (Or.inl hδ))
    · exact Or.inr ⟨hδ, h⟩
    · left
      rcases (h γ).resolve_left hg with hγ | hγ <;> simp [hγ, hδ]
  exact Or.inl (outside_exception m γ δ hg ha (Or.inr h))

/-- Necessity on the strict chart, for both metrics and over any field of
characteristic different from two. -/
theorem chart_necessary (m : Bool) (γ δ : F) (hg : γ ≠ 0)
    (ha : ChartAssoc m γ δ) :
    δ = -(γ ^ 2) ∨ (Nat.card F = 3 ∧ δ = 1) := by
  rcases chart_necessary_cases m γ δ hg ha with h | ⟨hδ, hall⟩
  · exact Or.inl h
  exact Or.inr ⟨card_of_three_values hall, hδ⟩

end AnchorProducts
