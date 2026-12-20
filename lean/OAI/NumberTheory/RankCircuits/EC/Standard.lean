module
public import OAI.NumberTheory.RankCircuits.EC.Curve

/-!
# The mathlib point model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open WeierstrassCurve Affine

def standard (a b : ℤ) (F : Type*) [Field F] :=
  ((shortCurve a b).map (Int.castRingHom F)).toAffine

abbrev Points (a b : ℤ) (F : Type*) [Field F] := (standard a b F).Point

lemma shortCurve_delta (a b) : (shortCurve a b).Δ = discriminant a b := by
  simp [shortCurve,discriminant,Δ,b₂,b₄,b₆,b₈]
  ring

namespace standard

variable {a b : ℤ} {F : Type*} [Field F]

lemma nonsingular (s : Smooth a b F) (x y) :
    (standard a b F).Nonsingular x y ↔ On a b x y := by
  have h : (standard a b F).Δ ≠ 0 := by
    simp only [standard,toAffine,map_Δ,shortCurve_delta]
    exact s
  rw [←equation_iff_nonsingular_of_Δ_ne_zero h,equation_iff]
  simp [standard,toAffine,shortCurve,On]

lemma neg_y (x y) : (standard a b F).negY x y = -y := by
  simp [negY,standard,toAffine,shortCurve]

def x : Points a b F → F
  | .zero => 0
  | .some u _ _ => u

def y : Points a b F → F
  | .zero => 0
  | .some _ v _ => v

lemma some_ne (x y) (h : (standard a b F).Nonsingular x y) :
    Point.some x y h ≠ 0 := nofun

variable [DecidableEq F]

lemma slope {x y u v : F} (h : On a b x y) (h' : On a b u v)
    (ne : ¬ (x = u ∧ y = (standard a b F).negY u v)) :
    Slope a x y u v ((standard a b F).slope x u y v) := by
  rcases ne_or_eq x u with hx|rfl
  · rw [slope_of_X_ne hx]
    exact .of_ne h h' hx (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))
  have ny := mt (And.intro rfl) ne
  have eq : y = v := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((show y^2 = _ from h).trans (show v^2 = _ from h').symm)).resolve_right
      (by rwa [neg_y] at ny)

  subst v
  rw [slope_of_Y_ne rfl ny]
  apply Slope.self
  rw [show 2*y = y - (standard a b F).negY x y by rw [neg_y]; ring,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ny)]
  simp [standard,toAffine,shortCurve]

def curve (s : Smooth a b F) : Curve a b F (Points a b F) where
  smooth := s
  x := x
  y := y
  x0 := rfl
  y0 := rfl
  on := by
    rintro (_|⟨u,v,h⟩) hp
    · exact (hp rfl).elim
    exact (nonsingular s u v).mp h
  exists_pt := by
    intro u v h
    have ns := (nonsingular s u v).mpr h
    exact ⟨_,some_ne u v ns,rfl,rfl⟩
  inj := by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,h'⟩) hp hq e e'
    all_goals first | exact (hp rfl).elim | exact (hq rfl).elim | skip
    change x = u at e
    change y = v at e'
    subst u v; rfl
  x_neg := by
    rintro (_|_)
    · rfl
    rw [Point.neg_some]; rfl
  y_neg := by
    rintro (_|_)
    · exact (neg_zero).symm
    rw [Point.neg_some]
    exact neg_y ..
  add := by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,h'⟩) hp hq ne
    all_goals first | exact (hp rfl).elim | exact (hq rfl).elim | skip

    have nv : ¬ (x = u ∧ y = (standard a b F).negY u v) := by
      rintro ⟨rfl,rfl⟩
      exact ne (eq_neg_iff_add_eq_zero.mp (by rw [Point.neg_some]))
    rw [Point.add_some nv]
    simp only [standard.x,standard.y]
    refine ⟨_, slope ((nonsingular s ..).mp h) ((nonsingular s ..).mp h') nv, ?_, ?_⟩
    · simp [addX,standard,toAffine,shortCurve]
    · rw [addY,neg_y,negAddY]; ring

end standard

lemma Curve.finite {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G]
    (E : Curve a b F G) [Finite F] : Finite G := by
  classical
  refine Finite.of_injective (fun p ↦ (decide (p = 0), E.x p, E.y p)) ?_
  intro p q e
  simp only [Prod.mk.injEq,decide_eq_decide] at e
  exact E.ext e.1 e.2.1 e.2.2

end OAI.NumberTheory.RankCircuits.EC
