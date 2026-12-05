module

public import OAI.Yamabe.RoundSphere.Stereographic
public import OAI.Yamabe.RoundSphere.Transition
public import OAI.Yamabe.Monopole.SpinAxes

/-! Two compatible stereographic charts, a solder form and a spin bundle describe the round geometry on a manifold diffeomorphic to the standard four-sphere. -/

namespace OAI

/-! A package describing the round geometry of a sphere by a pair of charts. -/

@[expose] public noncomputable section

namespace Yamabe.RoundSphere

open Monopole Manifolds
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]

def spinTransition (x : E4) : Spin4 := (unitQuaternion x, (unitQuaternion x)⁻¹)

structure RoundGeometry (P : Bundle X SO4) where
  spherical : DiffeomorphicSphere X
  solderForm : Solder X E4
  smoothBundle : P.Regular ⊤
  smoothSolder : P.SmoothSolder ⊤ solderForm
  positiveChart : StereographicCharts X
  negativeChart : StereographicCharts X
  pos_zero : positiveChart.f 0 = negativeChart.pole
  neg_zero : negativeChart.f 0 = positiveChart.pole
  chartTransition_eq {x : E4} (hx : x ≠ 0) : negativeChart.f (chartTransition x) = positiveChart.f x
  spinBundle : Bundle X Spin4
  spin_good : spinBundle.Regular ⊤
  spin_rot : spinBundle.push Spin4.rot = P
  frame_pos : X → Spin4
  frame_neg : X → Spin4
  frame_pos_smooth : spinBundle.SmoothFrameOn ⊤ frame_pos positiveChart.region
  frame_neg_smooth : spinBundle.SmoothFrameOn ⊤ frame_neg negativeChart.region
  conformal_pos (x v : E4) :
    solderForm (positiveChart.f x) (diff positiveChart.f x v) =
      conformalFactor x • SO4.val (Spin4.rot (frame_pos (positiveChart.f x))) v
  conformal_neg (x v : E4) :
    solderForm (negativeChart.f x) (diff negativeChart.f x v) =
      conformalFactor x • SO4.val (Spin4.rot (frame_neg (negativeChart.f x))) v
  clutch {x : E4} (hx : x ≠ 0) :
    (frame_neg (positiveChart.f x))⁻¹ * frame_pos (positiveChart.f x) = spinTransition x

namespace RoundGeometry

variable {P : Bundle X SO4} (r : RoundGeometry P)

abbrev g : Riemannian X := r.solderForm.metric

theorem ne : r.positiveChart.pole ≠ r.negativeChart.pole := r.neg_zero ▸ r.negativeChart.ne 0

theorem cover (x : X) : x ∈ r.positiveChart.region ∨ x ∈ r.negativeChart.region := by
  by_cases h : x = r.positiveChart.pole
  · exact .inr (h.symm ▸ r.ne)
  · exact .inl h

theorem union_eq_univ : r.positiveChart.region ∪ r.negativeChart.region = Set.univ :=
  Set.eq_univ_of_forall r.cover

theorem chartTransition_eq' {x : E4} (hx : x ≠ 0) : r.positiveChart.f
    (chartTransition x) = r.negativeChart.f x := by
  rw [← r.chartTransition_eq (chartTransition_ne hx), chartTransition_chartTransition]

theorem overlap_pos {x : E4} : r.positiveChart.f x ∈ r.negativeChart.region ↔ x ≠ 0 := by
  change r.positiveChart.f x ≠ r.negativeChart.pole ↔ _
  rw [← r.pos_zero, Ne, r.positiveChart.injective.eq_iff]

theorem overlap_neg {x : E4} : r.negativeChart.f x ∈ r.positiveChart.region ↔ x ≠ 0 := by
  change r.negativeChart.f x ≠ r.positiveChart.pole ↔ _
  rw [← r.neg_zero, Ne, r.negativeChart.injective.eq_iff]

end RoundGeometry
end Yamabe.RoundSphere

end

end OAI
