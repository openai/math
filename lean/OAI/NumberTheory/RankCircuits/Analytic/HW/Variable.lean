module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW.VC

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (E : WeierstrassCurve F) (c : VariableChange F)

def X (x : F) : F := c.u^2 * x + c.r
def Y (x y : F) : F := c.u^3 * y + c.s*c.u^2*x + c.t

local notation "A" => toAffine E
local notation "B" => toAffine (c • E)

lemma negY_Y (x y : F) : negY A (X c x) (Y c x y) = Y c x (negY B x y) := by
  simp only [negY, X, Y, toAffine, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring


lemma equation (x y : F) : Equation A (X c x) (Y c x y) ↔ Equation B x y := by
  rw [equation_iff', equation_iff']
  refine Iff.trans ?_ (mul_eq_zero_iff_left (pow_ne_zero 6 c.u.ne_zero))
  apply iff_of_eq
  congr 1
  simp only [X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma X_bij : Function.Bijective (X c) := by
  unfold X
  exact (Equiv.addRight _).bijective.comp (Equiv.mulLeft₀ _ (pow_ne_zero _ c.u.ne_zero)).bijective

lemma Y_bij (x : F) : Function.Bijective (Y c x) := by
  unfold Y
  exact (Equiv.addRight _).bijective.comp ((Equiv.addRight _).bijective.comp
    (Equiv.mulLeft₀ _ (pow_ne_zero _ c.u.ne_zero)).bijective)



def dy (e : Affine F) (x y : F) : F := y - e.negY x y

def dx (e : Affine F) (x y : F) : F := 3*x^2 + 2*e.a₂*x + e.a₄ - e.a₁*y

lemma dy_Y (x y : F) : dy A (X c x) (Y c x y) = c.u^3 * dy B x y := by
  rw [dy, dy, negY_Y]
  unfold Y
  ring

lemma dx_Y (x y : F) :
    dx A (X c x) (Y c x y) = c.u^3 * (c.u * dx B x y + c.s * dy B x y) := by
  simp only [dx, dy, negY, X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, Units.val_inv_eq_inv_val]
  field_simp
  ring


lemma slope_Y [DecidableEq F] {x y x' y' : F}
    (h : Equation B x y) (h' : Equation B x' y') (hne : ¬(x = x' ∧ y = negY B x' y')) :
    slope A (X c x) (X c x') (Y c x y) (Y c x' y') = c.u * slope B x x' y y' + c.s := by
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ negY B x y' := fun e => hne ⟨rfl, e⟩
    obtain rfl := Y_eq_of_Y_ne h h' rfl hy
    rw [slope_of_Y_ne rfl (by rw [negY_Y]; exact (Y_bij c _).1.ne hy), slope_of_Y_ne rfl hy]
    change dx A _ _ / dy A _ _ = _ * (dx B _ _ / dy B _ _) + _
    rw [dx_Y, dy_Y]
    have : dy B x y ≠ 0 := sub_ne_zero.mpr hy
    field_simp
  · rw [slope_of_X_ne ((X_bij c).1.ne hx), slope_of_X_ne hx,
      show X c x - X c x' = c.u^2 * (x-x') by unfold X; ring]
    have := sub_ne_zero.mpr hx
    unfold Y
    field_simp
    ring


lemma addX_X (x x' l : F) :
    addX A (X c x) (X c x') (c.u*l+c.s) = X c (addX B x x' l) := by
  simp only [addX, X, toAffine, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma addY_Y (x x' y l : F) :
    addY A (X c x) (X c x') (Y c x y) (c.u*l+c.s) =
      Y c (addX B x x' l) (addY B x x' y l) := by
  rw [addY, addY, negAddY, negAddY, addX_X, ← negY_Y]
  congr 1
  unfold X Y
  ring

variable [E.IsElliptic]

lemma ns (x y : F) : Nonsingular A (X c x) (Y c x y) ↔ Nonsingular B x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation]

def point : Point B → Point A
  | .zero => .zero
  | .some x y h => .some _ _ ((ns E c x y).mpr h)


lemma bij_point : Function.Bijective (point E c) := by
  constructor
  · rintro (_|⟨x,y,h⟩) (_|⟨x',y',h'⟩) he <;> simp only [point, Point.some.injEq] at he
    · rfl
    · cases he
    · cases he
    · obtain rfl := (X_bij c).1 he.1
      obtain rfl := (Y_bij c _).1 he.2
      rfl
  · rintro (_|⟨x,y,h⟩)
    · exact ⟨.zero, rfl⟩
    obtain ⟨x, rfl⟩ := (X_bij c).2 x
    obtain ⟨y, rfl⟩ := (Y_bij c x).2 y
    exact ⟨.some _ _ ((ns E c x y).mp h), rfl⟩

variable [DecidableEq F]

lemma point_add (p q : Point B) : point E c (p + q) = point E c p + point E c q := by
  have hz : point E c 0 = 0 := rfl
  rcases p with _|⟨x,y,h⟩
  · rw [← Point.zero_def, hz, zero_add, zero_add]
  rcases q with _|⟨x',y',h'⟩
  · rw [← Point.zero_def, hz, add_zero, add_zero]
  by_cases he : x = x' ∧ y = negY B x' y'
  · obtain ⟨rfl, he⟩ := he
    rw [Point.add_of_Y_eq rfl he, hz, point, point,
      Point.add_of_Y_eq rfl (by rw [negY_Y, he])]
  rw [Point.add_some he, point, point, point, Point.add_some, Point.some.injEq,
    slope_Y E c h.1 h'.1 he, addX_X, addY_Y]
  · exact ⟨rfl, rfl⟩

  · rw [negY_Y]
    rintro ⟨hx,hy⟩
    obtain rfl := (X_bij c).1 hx
    exact he ⟨rfl, (Y_bij c _).1 hy⟩

/-- Points after variable change are (additively) equivalent
to the original points. -/
def equiv : Point B ≃+ Point A where
  toEquiv := Equiv.ofBijective _ (bij_point E c)
  map_add' := point_add E c

end OAI.NumberTheory.RankCircuits.HW.VC
