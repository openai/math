module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Formula
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Offset is the regular level hypersurface of squared determinant modulus. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Langlands

open Matrix Rep Langlands.MGL _root_.NumberField Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

public abbrev LieBox := S.BoxMat (Arch F)

@[expose] public def energy (x : S.LieBox) : ℝ :=
  ∏ v : InfinitePlace F, (‖x.det v‖ ^ 2) ^ absDegree v.Comp

public lemma energy_smooth (m : WithTop ℕ∞) : ContDiff ℝ m S.energy := by
  have entry (i j) : ContDiff ℝ m (fun x : S.LieBox => x i j) := by
    let p : S.LieBox →ₗ[ℝ] Arch F :=
      ⟨⟨fun x => x i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact p.toContinuousLinearMap.contDiff
  have det' : ContDiff ℝ m (fun x : S.LieBox => x.det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => entry ..)
  refine contDiff_prod fun v _ => ContDiff.pow ?_ _
  let i : v.Comp →L[ℝ] ℂ :=
    v.compEmbedding.toAddMonoidHom.toRealLinearMap v.isometry_compEmbedding.continuous
  let p : Arch F →L[ℝ] v.Comp := ContinuousLinearMap.proj v
  have hi (x) : ‖i x‖ = ‖x‖ := v.isometry_compEmbedding.norm_map_of_map_zero (map_zero _) x
  simpa only [Function.comp_apply, hi] using!
    ContDiff.norm_sq (𝕜 := ℂ) (i.contDiff.comp (p.contDiff.comp det'))

private lemma scalar (r : ℝ) : S.energy (r • 1) =
    r ^ ∑ v : InfinitePlace F, (2 * S.n) * absDegree v.Comp := by
  rw [energy, ← IsScalarTower.algebraMap_smul (Arch F) r 1, det_smul,
    det_one, mul_one, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Pi.pow_apply, norm_pow]
  change ((‖algebraMap ℝ v.Comp r‖ ^ _) ^ 2) ^ _ = _
  rw [norm_algebraMap', Real.norm_eq_abs, Fintype.card_fin,
    pow_right_comm |r|, sq_abs, pow_mul r, pow_mul r]

public lemma energy_one : S.energy 1 = 1 := by simpa using S.scalar 1

public lemma regular_energy : ∃ D : S.LieBox →L[ℝ] ℝ, HasStrictFDerivAt S.energy D 1 ∧ D ≠ 0 := by
  let n := ∑ v : InfinitePlace F, (2 * S.n) * absDegree v.Comp
  have hn : 0 < n :=
    Finset.sum_pos (fun v _ => mul_pos (by have := S.hn; omega) (absDegree_pos _)) Finset.univ_nonempty
  let D := fderiv ℝ S.energy 1
  have h : HasStrictFDerivAt S.energy D 1 := (S.energy_smooth 1).hasStrictFDerivAt one_ne_zero
  refine ⟨D, h, fun hz => ?_⟩
  have a : HasDerivAt (fun r : ℝ => S.energy (r • 1)) (D 1) 1 :=
    (show HasFDerivAt S.energy D ((1 : ℝ) • 1) by simpa using h.hasFDerivAt).comp_hasDerivAt _
      (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (1 : S.LieBox))
  simp_rw [scalar] at a
  have := a.unique (hasDerivAt_pow n 1)
  exact (show (n : ℝ) ≠ 0 by positivity) (by simpa [hz] using this.symm)

public lemma energy_arch (g : ArchGL S.n F) :
    S.energy (weave _ g).val = detNorm (ofArch g) ^ 2 := by
  have he : Function.Injective (Place.infinite (K := F)) := fun _ _ => Place.infinite.inj
  rw [energy, ← (hasProd_detNorm (ofArch g)).tprod_eq, ← he.tprod_eq ?_,
    tprod_fintype, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun v _ => ?_
    have e : (weave _ g).val.det v = (g v).val.det :=
      (Pi.evalRingHom (fun v : InfinitePlace F => v.Comp) v).map_det (weave _ g).val
    rw [e, eval_ofArch_infinite g v, detNorm_eq_modulus, coe_modulus,
      pow_right_comm]
  · rintro (v|v) hv
    · exact (hv ((congrArg detNorm (eval_ofArch_finite g v)).trans (map_one _))).elim
    · exact ⟨_, rfl⟩

public lemma mem_offset (g : ArchGL S.n F) :
    g ∈ offsetSubgroup S.n F ↔ S.energy (weave _ g).val = S.energy 1 := by
  rw [energy_one, energy_arch, ← one_pow 2, sq_eq_sq₀ (detNorm_pos _).le zero_le_one]
  exact logDet_eq_one

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
