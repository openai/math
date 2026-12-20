module

public import OAI.NumberTheory.RankCircuits.Momentum.Defect
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Absolute continuity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

private lemma ac_pi {μ ρ : Measure ℝ} [SigmaFinite μ] [SigmaFinite ρ] (h : μ ≪ ρ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ρ) := by
  induction n with
  | zero =>
    rw [show (fun _ : Fin 0 => μ) = fun _ => ρ from funext fun i => Fin.elim0 i]
  | succ n ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ => μ) (0 : Fin (n+1))).symm _).map_eq,
      ← ((measurePreserving_piFinSuccAbove (fun _ => ρ) (0 : Fin (n+1))).symm _).map_eq]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma ac_stdGaussian : stdGaussian E ≪ volume := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  rw [← e.measurePreserving.map_eq, ← stdGaussian_map e]
  apply Measure.AbsolutelyContinuous.map _ e.measurePreserving.measurable
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp _).map_eq]
  exact (ac_pi (gaussianReal_absolutelyContinuous 0 one_ne_zero) _).map
    (PiLp.volume_preserving_toLp _).measurable

lemma ac_Λ : Λ E ≪ volume := by
  rw [Λ_eq_blend, blend]
  refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (Measure.AbsolutelyContinuous.mk fun s hs h => ?_)
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_pos_homogeneousLaw] with r hr
  change stdGaussian E ((r • ·) ⁻¹' s) = 0
  apply ac_stdGaussian
  rw [Measure.addHaar_preimage_smul _ hr.ne', h, mul_zero]

lemma ac_ν (t) : ν E t ≪ volume :=
  (Measure.absolutelyContinuous_of_le (ν_le_Λ E t)).trans (ac_Λ E)

end OAI.NumberTheory.RankCircuits.Momentum
