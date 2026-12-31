module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.LocalLawDefs
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Relative displacement (`fc:localu:disp`)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open Geometry.Langlands

open MeasureTheory Filter

/-- The relative-displacement geometry exists. -/
public theorem geometry {X : Type*} [Lattice X] [Ranked X] [RankCC X]
    (S : Shifts X) : Nonempty (Geometry S) := by
  have reach (x y : X) : ∃ t, x ≤ S.move y t := by
    obtain ⟨_, t, _, h⟩ := S.reach y x
    exact ⟨t, h⟩
  let : BT X := BT.ofBounded 1 zero_le_one S.move S.zero S.add S.mono
    (by simpa only [one_mul] using S.rk_move) reach
  let := BT.metricSpace X
  have : BTMetric X := ⟨fun _ _ => rfl⟩
  have := BT.AptAPI.flat X
  refine ⟨{
    law := displacement
    displaces := ?_
    mean := integral_displacement
    abs_mean := integral_abs_displacement
    dist_sq := fun x y => (integral_sq_displacement x y).symm
    cat := BT.cat X
    lub := fun x y _ => BT.isLUB_interp x y
    glb := fun x y _ => BT.isGLB_interp x y
    monotone := fun _ _ _ _ t h k => BT.interp_mono h k t
    affine := fun x y _ => BT.rk_interp x y
    shift := fun x y a b _ h k => BT.interp_shift_shift x y h k a b
    convex := ?_
  }⟩
  · intro x y ν
    constructor
    · intro h
      obtain ⟨C, hC⟩ := h.bounded
      have := h.prob
      symm
      refine displacement_eq _ _ (Integrable.of_bound measurable_id.aestronglyMeasurable C hC) ?_
      intro s
      rw [gap_shift_right]
      exact (h.calls s).symm
    · rintro rfl
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [← ofReal_measureReal (measure_ne_top _ _), displacement_univ]
        exact ENNReal.ofReal_one
      · obtain ⟨a, b, h, k⟩ := S.reach x y
        refine ⟨max (-a) b, ?_⟩
        filter_upwards [(le_ae_displacement x y).2 h, (ae_displacement_le x y).2 k] with t l u
        exact abs_le'.mpr ⟨le_max_of_le_right u, le_max_of_le_left (neg_le_neg l)⟩
      · intro s
        rw [integral_max_displacement, gap_shift_right]
        rfl
  · intro x y u v t ht kt
    have h : interp (x ⊓ u) (y ⊓ v) t ≤ interp x y t ⊓ interp u v t :=
      le_inf (BT.interp_mono inf_le_left inf_le_left t) (BT.interp_mono inf_le_right inf_le_right t)
    unfold gap
    apply le_trans (sub_le_sub_left (rk_mono h) _)
    rw [BT.rk_interp _ _ ht kt, BT.rk_interp _ _ ht kt]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
