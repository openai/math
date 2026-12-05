module

public import OAI.Yamabe.Surgery.FillingCalibration

namespace OAI

/-!
# The two attaching maps for X(3,4,0)

`DoubleFilling` identifies the exterior of the two core tori with that in
`blockManifold`. The attaching formulas hold throughout the overlap of the
old and new tubes. They preserve the normal radius. Angles are in turns.

* On the arc torus, the meridian μ crosses the upper half of the normal
  disk from negative to positive first coordinate. The longitude λ increases
  the long angle by one at fixed short angle. In `attach_arc` the shift of
  the long angle winds once around the meridian, giving slope μ + λ.
* At the exceptional corner, `exceptionalChart.raw` identifies
  `(z,c,f)` with `(-z,c,f+1/2)`. Write τ for a half-turn in z and minus
  a half-turn in f. The old meridian has slope 2τ + f. With the new torus
  angles fixed, `attach_corner` sends one turn of the new meridian to
  3/2 turns in z, 4 turns in c and −3/2 turns in f, giving slope 3τ + 4c.

`doubleFilling_of_surgery` verifies both formulas for the filling used
in `OAI.Yamabe.ExoticSphere`.
-/

noncomputable section

set_option autoImplicit false

namespace Yamabe.Surgery

open Manifolds Set Drilling

/-- Description as both torus fillings with the prescribed slopes.
The marking only needs to be diffeomorphic off the core tori. -/
public structure DoubleFilling (X : MeasuredManifold.{0} (Rn 4)) where
  /-- The original tubes: arc and corner. -/
  old_arc : ArcTorus.TubeConditions ArcTorus.radius
  old_corner : DoubleCornerChart ArcTorus.cornerWidth exceptionalChart.raw
  disjoint : ∀ w : AmbientCapPoint, ‖w.1‖ < ArcTorus.cornerWidth →
    exceptionalChart.raw w ∉ ArcTorus.tube '' ArcTorus.zone
  /-- Identification with $M_0$, used even to match points on core tori. -/
  mark : blockManifold ≃ X
  exterior : ∀ x, x ∉ ArcTorus.coreTorus → x ∉ exceptionalChart.raw '' {w | w.1 = 0} →
    LocalDiffeomorphismAt ⊤ mark x
  /-- New arc tube. -/
  arc : ArcTorus.Coord → X
  arc_injective : InjOn arc ArcTorus.zone
  arc_localDiffeomorphismAt : ∀ w ∈ ArcTorus.zone, LocalDiffeomorphismAt ⊤ arc w
  winding : ℝ → ℝ → ℝ
  upper : ∀ p u : ℝ, 0 ≤ u → (p, u) ≠ (0, 0) →
    ContinuousAt (Function.uncurry winding) (p, u)
  lower : ∀ p u, u ≤ 0 → winding p u = if 0 < p then 1 else 0
  attach_arc : ∀ p t u h, ((p, t), (u, h)) ∈ ArcTorus.zone →
    arc ((p, t), (u, h)) =
      mark (ArcTorus.tube ((p, t + (winding p u : UnitAddCircle)), (u, h)))
  /-- New corner tube. -/
  corner : AmbientCapPoint → X
  corner_chart : CornerChart ArcTorus.cornerWidth corner
  attach_corner : ∀ z A b a, ‖z‖ < ArcTorus.cornerWidth →
    (2 : ℕ) • a = A + TorusCap.DiskBundle.arg z →
    corner (z, A, b) =
      mark (exceptionalChart.raw
        ((AddCircle.toCircle a : ℂ) * z, (8 : ℕ) • a + (3 : ℕ) • b, -((3 : ℕ) • a) - b))

open ExceptionalCap

private theorem tubes_disjoint (w : AmbientCapPoint) (h : ‖w.1‖ < ArcTorus.cornerWidth) :
    exceptionalChart.raw w ∉ ArcTorus.tube '' ArcTorus.zone :=
  ArcTorus.exceptional_disjoint
    ⟨(Complex.abs_re_le_norm w.1).trans_lt h, (Complex.abs_im_le_norm w.1).trans_lt h⟩

private theorem arc_mark_avoids_corner_core {x : blockManifold} (hx : x ∉ exceptionalChart.raw '' {w | w.1 = 0}) :
    ArcTorus.operation.mark x ∉ surgery.core := by
  rintro ⟨⟨z, A, b⟩, hz, h⟩
  change z = 0 at hz
  let w := halfBack 1 (z, ((circleLog A / 2 : ℝ) : UnitAddCircle), b)
  change ArcTorus.operation.mark (exceptionalChart.raw w) = _ at h
  have hw : w.1 = 0 := by simp [w, halfBack, hz]
  exact hx ⟨w, hw, ArcTorus.operation.mark.injective h⟩

/-- Both filling identifications on the witness. -/
public theorem doubleFilling_of_surgery : Nonempty (DoubleFilling filling) := by
  change Nonempty (DoubleFilling filledManifold)
  refine ⟨{
    old_arc := ArcTorus.tube_spec
    old_corner := exceptionalChart.cornerChart.mono arcFillingChart.pos (min_le_left ..)
    disjoint := tubes_disjoint
    mark := ArcTorus.operation.mark.trans operation.mark
    exterior := fun x ha hc =>
      (operation.isMarking.mark_localDiffeomorphismAt _ (arc_mark_avoids_corner_core hc)).comp (ArcTorus.operation.isMarking.mark_localDiffeomorphismAt _ ha)
    arc := operation.mark ∘ (ArcTorus.operation.mark ∘ ArcTorus.tube ∘ ArcTorus.surgery.twist)
    arc_injective := ?_
    arc_localDiffeomorphismAt := ?_
    winding := ArcTorus.MeridianTwist.wind ArcTorus.radius
    upper := ?_
    lower := fun _ _ => ArcTorus.MeridianTwist.wind_of_nonpos _ _
    attach_arc := fun _ _ _ _ _ => rfl
    corner := operation.mark ∘ surgery.tube ∘ surgery.twist
    corner_chart := ?_
    attach_corner := ?_
  }⟩
  · intro x hx y hy h
    have g := ArcTorus.surgery_good.twist_bij
    exact g.injOn hx hy (ArcTorus.tube_spec.injective (g.mapsTo hx) (g.mapsTo hy) <|
      ArcTorus.operation.mark.injective <| operation.mark.injective h)
  · intro w hw
    refine (operation.isMarking.mark_localDiffeomorphismAt _ ?_).comp (ArcTorus.operation.isMarking.new_localDiffeomorphismAt w hw)
    apply arc_mark_avoids_corner_core
    rintro ⟨v, hv, h⟩
    change v.1 = 0 at hv
    exact tubes_disjoint v (by rw [hv, norm_zero]; exact arcFillingChart.pos)
      ⟨_, ArcTorus.surgery_good.twist_bij.mapsTo hw, h.symm⟩
  · intro p u hu h
    apply ArcTorus.MeridianTwist.wind_continuousAt ArcTorus.tube_spec.pos
    change p ≠ 0 ∨ 0 < u
    rcases hu.eq_or_lt with rfl | hu
    · exact .inl fun hp => h (by rw [hp])
    · exact .inr hu
  · refine ⟨arcFillingChart.pos, ?_, operation.isMarking.new_localDiffeomorphismAt⟩
    intro x y hx hy h
    have g := surgery_good.twist_bij
    exact g.injOn hx hy (surgery_good.tube_injective (g.mapsTo hx) (g.mapsTo hy) <|
      operation.mark.injective h)
  · intro z A b a hz ha
    let w := (z, a, b)
    have hw : ‖(halfBack 1 w).1‖ < arcFillingChart.width := by
      rw [norm_halfBack, abs_one, one_mul]
      exact hz
    have he : surgery.twist (z, A, b) = doubleAngle w := by
      exact congrArg (fun t => (z, t, b)) ha.symm
    change operation.mark (capped 1 arcFillingChart.raw (surgery.twist (z, A, b))) =
      operation.mark (arcFillingChart.raw _)
    rw [he, arcFillingChart.cornerChart.capped_doubleAngle _ _ hw]
    simp [w, halfBack]

end Yamabe.Surgery

end

end OAI
