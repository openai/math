module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.FramePolar
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Access
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Polar
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Nori
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# The polarizing operation

Use the Weil operator and positivity just as in the gauge category;
the same rational polar form matrix is equivariant also for
multiplicative operations.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function Matrix Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Groups


open MumfordTate Cell
open scoped ComplexOrder

theorem FramePolar.assemblyStep [Access] [ArchTateTheory] [HodgePolar]
    (P : ProjectiveRanks) : FramePolar := by
  let c := hodgeGauge qbarMap weilParam
  refine ⟨fromGauge P c, ?_, ?_⟩
  · apply Units.ext
    change (gl1 ((GSys.tate qbarMap).T _)).val = 1
    rw [GSys.tate_gl1]
    simp [c, chi_hodgeGauge, weilParam]
  intro X i n _ _ r
  obtain ⟨ι,_,e,he⟩ := (PSpace.isProjective_iff_rel X.alg).mp X.projective
  have : Nonempty ι :=
    let ⟨k,_⟩ := PSpace.exists_mem_chart
      (PSpace.relSnd _ _ (e.hom Classical.ofNonempty))
    ⟨k⟩
  have hp : c.Polarizes := HodgePolar.polarizes qbarMap
  obtain ⟨x,h⟩ := hp.projective ι
  have p := h X.alg e X.dim X.smooth
    (fun _ => X.alg.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace ..) he
  have pol := (hp.polar _ _ p i).isPolarization r.pair.b
  have ec : r.c = ordinaryBasis _ _ _ r.pair.b := by
    ext a
    exact (r.bc a).trans (ordinaryBasis_apply _ _).symm
  let B := LinearMap.BilinForm.toMatrix r.c (p.formC i)
  refine ⟨B, ?_, ?_⟩
  · apply hom_of_read r.read (r.read.dual.lineTwist (readTate.linePow _))
    · unfold B
      rw [ec]
      exact pol.isHom.rat
    intro g
    have sim : (r.plain.T g).valᵀ * B * (r.plain.T g).val = ((g.chi:ℂ)⁻¹)^i • B :=
      matrix_similitude p (fun j => (g.act X j).toLinearMap)
        (fun _ _ _ h => g.cup X h) (g.act X 0).bijective
        (inv_ne_zero g.chi.ne_zero)
        (by erw [extendH_pullH, LinearEquiv.coe_coe,
          g.pull X (SP.projectiveSpace ι), g.hyperplane, map_smul]; rfl)
        r.c
    have gt : gl1 (aTate.T g) = g.chi := gl1.apply_symm_apply _
    rw [RSys.lineTwist_T, RSys.linePow_T, RSys.dual_T, gl_smul_val, glDual_val,
      map_zpow, gt, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, ← _root_.inv_zpow]
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← sim, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]
  · change (B * ((fromGauge P c).gl X r.c).val).PosDef
    unfold B
    rw [ec]
    erw [fromGauge_gl]
    exact pol.posDef

end OAI.NumberTheory.Transcendence.MixedTate.Andre
