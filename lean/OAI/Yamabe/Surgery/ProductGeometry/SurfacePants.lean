module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceStatic

namespace OAI

/-!
Symmetry of the static recipe. On bands we differentiate the affine
formula in cuff coordinates (lifted angle). Off all bands reduce to
symmetry of the hyperbolic pants.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Surgery.ProductGeometry
open Manifolds

namespace PantsCoframes

open Pants Klein Filter Topology

local notation "B" => ℝ × ℝ

theorem static_lift (i : Fin 3) {z : B} (hz : |z.1| < width) :
    SurfaceCalibration.pull (diff (cuffL i) z) (pantsStatic (cuffL i z)) = converted 0 z.1 := by
  change SurfaceCalibration.pull (diff (cuff i ∘ wrap) z) (pantsStatic (cuff i (wrap z))) = _
  rw [diff_comp ((cuff_invLocalDiffeomorphismAt i hz).smoothAt.of_le le_top) ((smooth_wrap z).of_le le_top),
    diff_wrap, SurfaceCalibration.pull_comp, SurfaceCalibration.pull_id]
  exact pantsStatic_cuff i hz

theorem static_symm_lift (σ : Equiv.Perm (Fin 3)) (b : Bool) {s : ℤ}
    (hs : (s : ℝ) = (if b then -1 else 1) * sg σ)
    (i : Fin 3) {z : B} (hz : |z.1| < width) :
    SurfaceCalibration.pull (diff (symm σ b) (cuffL i z)) (pantsStatic (symm σ b (cuffL i z))) =
      SurfaceCalibration.signed s (pantsStatic (cuffL i z)) := by

  -- Build the affine angle change and differentiate the collar relation.
  let L : (B) →L[ℝ] (B) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((s : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let T (y : B) := L y + (0, cAngle b (σ i) (sg σ * mark i))
  have T1 : (T z).1 = z.1 := add_zero _
  have hT : |(T z).1| < width := T1.symm ▸ hz
  have sa : SmoothAt 1 T z := SmoothAt.of_contDiff (L.contDiff.add contDiff_const)
  have dT : diff T z = L := by
    rw [diff_selfModel]
    exact (L.hasFDerivAt.add_const _).fderiv
  have e : symm σ b ∘ cuffL i =ᶠ[𝓝 z] cuffL (σ i) ∘ T := by
    filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds hz)] with y hy
    have ty : T y = (y.1,cAngle b (σ i) (sg σ * (y.2 + mark i))) := by
      refine Prod.ext (add_zero _) ?_
      change (s : ℝ) * y.2 + _ = _
      dsimp
      rw [hs]
      cases b <;> simp [cAngle] <;> ring
    rw [Function.comp_apply, Function.comp_apply, ty]
    exact symm_cuff i b σ y.1 y.2 hy
  have d := diff_congr e
  rw [diff_comp ((smooth_symm σ b _).of_le le_top) ((cuffL_localDiffeomorphismAt i hz).smoothAt.of_le le_top),
    diff_comp ((cuffL_localDiffeomorphismAt (σ i) hT).smoothAt.of_le le_top) sa, dT] at d

  -- Compare after pulling along the invertible derivative of this chart.
  apply pull_injective (cuffL_localDiffeomorphismAt i hz)
  rw [SurfaceCalibration.pull_signed, static_lift i hz, ← SurfaceCalibration.pull_comp, d, SurfaceCalibration.pull_comp,
    show symm σ b (cuffL i z) = _ from e.eq_of_nhds, Function.comp_apply, static_lift _ hT, T1]
  exact profile_turn _ (sign σ b hs) (fun v => by simp [L])

public theorem pantsStatic_symm (σ : Equiv.Perm (Fin 3)) (b : Bool) {s : ℤ}
    (hs : (s : ℝ) = (if b then -1 else 1) * sg σ) (x : Pants) :
    SurfaceCalibration.pull (diff (symm σ b) x) (pantsStatic (symm σ b x)) =
      SurfaceCalibration.signed s (pantsStatic x) := by
  by_cases e : ∃ i, x ∈ band i
  · obtain ⟨i,hi⟩ := e
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk'_surjective _ (inverseCollar i x).2
    let z : B := ((inverseCollar i x).1,t)
    have win : cuffL i z = x := by
      unfold cuffL
      rw [show (z.1, (z.2 : UnitAddCircle)) = inverseCollar i x from Prod.ext rfl ht,
        cuff_inverseCollar i x hi]
    simpa only [win] using static_symm_lift σ b hs i (z := z) (inverseCollar_width i x hi)
  · have n : ¬ ∃ i, symm σ b x ∈ band i := by
      rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := σ.surjective j
      exact e ⟨i, (depth_symm i b x σ).symm.trans_lt hj⟩

    rw [pantsStatic, dite_eq_right n, pantsStatic, dite_eq_right e]
    exact pantsHyper_symm σ b hs x

end PantsCoframes

export PantsCoframes (
  pantsHyper_flat
  pantsHyper_rep
  pantsHyper_regular
  pantsHyper_cuff
  pantsHyper_seamChart
  pantsHyper_symm
  pantsStatic_flat
  pantsStatic_rep
  pantsStatic_regular
  pantsStatic_area
  pantsStatic_hyper
  pantsStatic_cuff
  pantsStatic_symm
  pantsStatic_bounds
)

end Yamabe.Surgery.ProductGeometry

end

end OAI
