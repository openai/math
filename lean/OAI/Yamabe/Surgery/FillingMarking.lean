module

public import OAI.Yamabe.Surgery.ExceptionalCap.Filling

/-!
# The attaching maps of X(8j+3,11j+4,0)

`DoubleFilling j` identifies the exterior of the two core tori with that
in `blockManifold`. The attaching formulas hold on the whole overlap
of the old and new tubes. Both preserve the normal radius.

* At the arc torus the long angle winds once along the meridian μ.
  With λ the long longitude, the slope is μ + λ.
* At the exceptional corner, `exceptionalChart.raw` identifies
  `(z,c,f)` with `(-z,c,f+1/2)`. Write τ for half a turn in z and
  minus half a turn in f. The old meridian is 2τ + f. One turn of the
  new meridian gives (8j+3)/2 turns in z, 11j+4 turns in c and
  −(8j+3)/2 turns in f. Its slope is (8j+3)τ + (11j+4)c.

At j = 0 the meridian is 3τ + 4c. The angular change of coordinates
has columns (8, −3) and (−21, 8). Adding three copies of the first
to the second recovers (3, −1), the second longitude used for the
single X(3,4,0) filling. This basis change leaves the meridian slope
unchanged.
-/

namespace OAI

noncomputable section

namespace Yamabe.Surgery

open Manifolds Set Drilling

/-- Description as both torus fillings with the prescribed slopes.
The marking only needs to be diffeomorphic off the core tori. -/
public structure DoubleFilling (j : ℕ) (X : MeasuredManifold.{0} (Rn 4)) where
  /-- The original tubes: arc and corner. -/
  old_arc : ArcTorus.TubeConditions ArcTorus.radius
  old_corner : DoubleCornerChart ArcTorus.cornerWidth exceptionalChart.raw
  disjoint : ∀ w : AmbientCapPoint, ‖w.1‖ < ArcTorus.cornerWidth →
    exceptionalChart.raw w ∉ ArcTorus.tube '' ArcTorus.zone
  /-- The marking is defined on the whole block manifold, including its core tori. -/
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
  attach_corner : ∀ z A B a b, ‖z‖ < ArcTorus.cornerWidth →
    (2 : ℕ) • a = A + (8 * j + 1) • TorusCap.DiskBundle.arg z →
    b = B + j • TorusCap.DiskBundle.arg z →
    corner (z, A, B) =
      mark (exceptionalChart.raw
        ((AddCircle.toCircle a : ℂ) * z,
          (8 : ℕ) • a - (21 : ℕ) • b, -((3 : ℕ) • a) + (8 : ℕ) • b))

open ExceptionalCap

variable (j : ℕ)

private theorem tubes_disjoint (w : AmbientCapPoint) (h : ‖w.1‖ < ArcTorus.cornerWidth) :
    exceptionalChart.raw w ∉ ArcTorus.tube '' ArcTorus.zone :=
  ArcTorus.exceptional_disjoint
    ⟨(Complex.abs_re_le_norm w.1).trans_lt h, (Complex.abs_im_le_norm w.1).trans_lt h⟩

private theorem mark_avoids_corner {x : blockManifold} (hx : x ∉ exceptionalChart.raw '' {w | w.1 = 0}) :
    ArcTorus.operation.mark x ∉ (surgery j).core := by
  rintro ⟨⟨z, A, b⟩, hz, h⟩
  change z = 0 at hz
  let w := halfBack 1 (z, ((circleLog A / 2 : ℝ) : UnitAddCircle), b)
  change ArcTorus.operation.mark (exceptionalChart.raw w) = _ at h
  have hw : w.1 = 0 := by simp [w, halfBack, hz]
  exact hx ⟨w, hw, ArcTorus.operation.mark.injective h⟩

/-- Both filling identifications on the witness. -/
public theorem doubleFilling_of_surgery : Nonempty (DoubleFilling j (filling j)) := by
  change Nonempty (DoubleFilling j (filledManifold j))
  refine ⟨{
    old_arc := ArcTorus.tube_spec
    old_corner := exceptionalChart.cornerChart.mono arcFillingChart.pos (min_le_left ..)
    disjoint := tubes_disjoint
    mark := ArcTorus.operation.mark.trans (operation j).mark
    exterior := fun x ha hc =>
      ((operation j).isMarking.mark_localDiffeomorphismAt _ (mark_avoids_corner j hc)).comp (ArcTorus.operation.isMarking.mark_localDiffeomorphismAt _ ha)
    arc := (operation j).mark ∘ (ArcTorus.operation.mark ∘ ArcTorus.tube ∘ ArcTorus.surgery.twist)
    arc_injective := ?_
    arc_localDiffeomorphismAt := ?_
    winding := ArcTorus.MeridianTwist.wind ArcTorus.radius
    upper := ?_
    lower := fun _ _ => ArcTorus.MeridianTwist.wind_of_nonpos _ _
    attach_arc := fun _ _ _ _ _ => rfl
    corner := (operation j).mark ∘ (surgery j).tube ∘ (surgery j).twist
    corner_chart := ?_
    attach_corner := ?_
  }⟩
  · intro x hx y hy h
    have g := ArcTorus.surgery_good.twist_bij
    exact g.injOn hx hy (ArcTorus.tube_spec.injective (g.mapsTo hx) (g.mapsTo hy) <|
      ArcTorus.operation.mark.injective <| (operation j).mark.injective h)
  · intro w hw
    refine ((operation j).isMarking.mark_localDiffeomorphismAt _ ?_).comp (ArcTorus.operation.isMarking.new_localDiffeomorphismAt w hw)
    apply mark_avoids_corner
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
  · refine ⟨arcFillingChart.pos, ?_, (operation j).isMarking.new_localDiffeomorphismAt⟩
    intro x y hx hy h
    have g := (surgery_good j).twist_bij
    exact g.injOn hx hy ((surgery_good j).tube_injective (g.mapsTo hx) (g.mapsTo hy) <|
      (operation j).mark.injective h)
  · -- On the corner replace the twist/map by double-cover coordinates.
    intro z A B a b hz ha hb
    let w := (z, a, b)
    have hw : ‖(halfBack 1 w).1‖ < arcFillingChart.width := by
      rw [norm_halfBack, abs_one, one_mul]
      exact hz
    have he : (surgery j).twist (z, A, B) = doubleAngle w := by
      exact congrArg₂ (fun t v => (z, t, v)) ha.symm hb.symm
    change (operation j).mark (capped 1 arcFillingChart.raw ((surgery j).twist (z, A, B))) =
      (operation j).mark (arcFillingChart.raw _)
    rw [he, arcFillingChart.cornerChart.capped_doubleAngle _ _ hw]
    simp [w, halfBack]

end Yamabe.Surgery

end

end OAI
