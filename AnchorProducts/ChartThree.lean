import AnchorProducts.Scalar

/-! The additional associative law on the restricted chart over a field of order three. -/

namespace AnchorProducts

variable {F : Type} [Field F] [NeZero (2 : F)]

namespace ThreePointChart

private lemma char_three (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) : (3 : F) = 0 := by
  rcases h3 2 with h | h | h
  · exact (NeZero.ne (2 : F) h).elim
  · exfalso
    apply one_ne_zero (α := F)
    linear_combination h
  · linear_combination h

omit [NeZero (2 : F)] in
private lemma square_one (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1)
    {a : F} (ha : a ≠ 0) : a ^ 2 = 1 := by
  rcases h3 a with h | h | h
  · exact (ha h).elim
  · rw [h, one_pow]
  · rw [h]; ring

omit [NeZero (2 : F)] in
private lemma chart_values (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1)
    {a : F} (ha : 1 + a ≠ 0) : a = 0 ∨ a = 1 := by
  rcases h3 a with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (ha (by rw [h, add_neg_cancel])).elim

-- The plane perpendicular to a unit vector has no nonzero null vectors.
-- Write w = C(x,y). Then C(y,w) = 0 and C(x,w) = -y. For any t,
-- the triple product gives B(t,w) y = B(t,y) w. Applying C(x,-) and
-- then B(t,-) forces B(t,w)^2 = -B(t,y)^2.
private lemma null_perp {C : Cross F} {B : Form F} (L : Laws C B)
    (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1)
    {x y : V F} (hx : B x x = 1) (hy : B y y = 0) (hxy : B x y = 0) :
    y = 0 := by
  let w := C x y
  have yw : C y w = 0 := by
    rw [show w = C x y from rfl, L.triple, L.symm y x, hxy, hy, zero_smul,
      zero_smul, sub_zero]
  have xw : C x w = -y := by
    rw [show w = C x y from rfl, L.triple, hxy, hx, zero_smul, one_smul, zero_sub]
  apply L.nondeg
  intro t
  rw [L.symm y t]
  by_contra nt
  have rel : B t w • y = B t y • w := by
    apply sub_eq_zero.mp
    rw [← L.triple, yw, map_zero]
  have h := congrArg (B t) (congrArg (C x) rel)
  simp only [map_smul, xw, map_neg, smul_eq_mul] at h
  change B t w * B t w = B t y * -B t y at h
  have sq : B t w ^ 2 = -1 := by
    linear_combination h - square_one h3 nt
  by_cases tw : B t w = 0
  · simp [tw] at sq
  · rw [square_one h3 tw] at sq
    apply NeZero.ne (2 : F)
    linear_combination sq

private lemma unit_eq {C : Cross F} {B : Form F} (L : Laws C B)
    (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1)
    {x y : V F} (hx : B x x = 1) (hy : B y y = 1) (hxy : B x y = 1) :
    x = y := by
  apply sub_eq_zero.mp
  apply null_perp L h3 hx
  · simp only [map_sub, LinearMap.sub_apply, L.symm y x, hx, hy, hxy, sub_self]
  · rw [map_sub, hx, hxy, sub_self]

-- Any legal pair of nonzero inputs has equal norms. A mixed pair would
-- either have a null vector perpendicular to a unit vector or leave the chart.
private lemma pair_equal (m : Bool) {γ : F}
    (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) (hg : γ ≠ 0)
    {x y : V F} (hx : InChart m x) (hy : InChart m y) (nx : x ≠ 0) (ny : y ≠ 0)
    (hd : 1 + 1 * metric m x y ≠ 0) (hp : InChart m (star m γ 1 x y)) :
    metric m x x = metric m y y := by
  have hd' : 1 + metric m x y ≠ 0 := by simpa using hd
  have hp' := hp
  unfold InChart at hp'
  rw [star_norm, square_one h3 hd, square_one h3 hg, div_one, one_mul] at hp'
  rcases chart_values h3 hx with x0 | x1 <;> rcases chart_values h3 hy with y0 | y1
  · exact x0.trans y0.symm
  · rcases chart_values h3 hd' with a0 | a1
    · exact (nx (null_perp (scalar_laws m) h3 y1 x0
        (((scalar_laws m).symm y x).trans a0))).elim
    · exfalso
      apply hp'
      rw [x0, y1, a1]
      linear_combination char_three h3
  · rcases chart_values h3 hd' with a0 | a1
    · exact (ny (null_perp (scalar_laws m) h3 x1 y0 a0)).elim
    · exfalso
      apply hp'
      rw [x1, y0, a1]
      linear_combination char_three h3
  · exact x1.trans y1.symm

-- For equal input norms the output norm is the inner product. A nonzero
-- output has the same norm as its next partner. A zero output also forces
-- both input norms to vanish, by projecting the numerator onto x.
private lemma pair_dot (m : Bool) {γ : F}
    (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) (hg : γ ≠ 0)
    {x y : V F} (hx : InChart m x) (hd : 1 + 1 * metric m x y ≠ 0)
    (he : metric m x x = metric m y y)
    (next : star m γ 1 x y ≠ 0 →
      metric m (star m γ 1 x y) (star m γ 1 x y) = metric m x x) :
    metric m x y = metric m x x := by
  have hd' : 1 + metric m x y ≠ 0 := by simpa using hd
  have sq : ∀ a : F, 1 + a ≠ 0 → a ^ 2 = a := by
    intro a ha
    rcases chart_values h3 ha with e | e <;> rw [e] <;> ring
  have out : metric m (star m γ 1 x y) (star m γ 1 x y) = metric m x y := by
    rw [star_norm, square_one h3 hd, square_one h3 hg, div_one, one_mul, ← he,
      ← pow_two, sq _ hx, sq _ hd']
    linear_combination metric m x x * char_three h3
  by_cases hp : star m γ 1 x y = 0
  · have a0 : metric m x y = 0 := by rw [← out, hp, map_zero]
    have proj : metric m x (star m γ 1 x y) = metric m x x := by
      simp [star, product, LinearMap.smul_apply, map_smul, a0, (scalar_laws m).perp]
    rw [hp, map_zero] at proj
    exact a0.trans proj
  exact out.symm.trans (next hp)

end ThreePointChart

open ThreePointChart in
theorem chart_three (m : Bool) (γ : F) (hg : γ ≠ 0)
    (h3 : ∀ w : F, w = 0 ∨ w = 1 ∨ w = -1) : ChartAssoc m γ 1 := by
  intro x y z hx hy hz hxy hyz hl hr hp hq hleft hright
  apply star_assoc_of_balance m γ 1 x y z hxy hyz
  by_cases nx : x = 0
  · simp [nx]
  by_cases ny : y = 0
  · simp [ny]
  by_cases nz : z = 0
  · simp [nz]
  have xy := pair_equal m h3 hg hx hy nx ny hxy hp
  have yz := pair_equal m h3 hg hy hz ny nz hyz hq
  have a := pair_dot m h3 hg hx hxy xy (fun np =>
    (pair_equal m h3 hg hp hz np nz hl hleft).trans (xy.trans yz).symm)
  have b := pair_dot m h3 hg hy hyz yz (fun nq =>
    (pair_equal m h3 hg hx hq nx nq hr hright).symm.trans xy)
  rw [a, b, ← xy]
  rcases chart_values h3 hx with x0 | x1
  · simp [x0]
  · have y1 := xy.symm.trans x1
    have z1 := yz.symm.trans y1
    have e := unit_eq (scalar_laws m) h3 x1 y1 (a.trans x1)
    have f := unit_eq (scalar_laws m) h3 y1 z1 (b.trans y1)
    rw [e, f]

end AnchorProducts
