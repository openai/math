module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.UniformRing

/-!
# Extending norm-rescaling embeddings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

open Topology

variable {K L : Type*} [NormedField K] [NormedField L]

def Scales (r : ℝ) (f : K →+* L) : Prop :=
  ∀ x, ‖f x‖ = ‖x‖ ^ r

namespace Scales
variable {r : ℝ} {f : K →+* L} (hr : 0 < r) (h : Scales r f)
include hr h

lemma inducing : IsUniformInducing f := by
  have d x y : dist (f x) (f y) = dist x y ^ r := by
    rw [dist_eq_norm, ← map_sub, h, dist_eq_norm]
  refine Metric.isUniformInducing_iff.mpr ⟨Metric.uniformContinuous_iff.mpr ?_, ?_⟩
  · exact fun ε he => ⟨ε ^ r⁻¹, by positivity, fun {x y} g => (d ..).trans_lt
      ((Real.lt_rpow_inv_iff_of_pos dist_nonneg he.le hr).mp g)⟩
  · refine fun ε he => ⟨ε ^ r, by positivity, fun {x y} g => ?_⟩
    exact (Real.rpow_lt_rpow_iff dist_nonneg he.le hr).mp ((d ..).symm.trans_lt g)

lemma extend_dense {F : Type*} [NormedField F] [CompleteSpace L]
    (i : K →+* F) (isom : Isometry i) (hd : DenseRange i) :
    ∃ g : F →+* L, Scales r g ∧ ∀ x, g (i x) = f x := by
  have e := isom.isUniformInducing
  have c := (h.inducing hr).uniformContinuous
  let g := IsDenseInducing.extendRingHom e hd c
  have cg : Continuous g := (uniformContinuous_uniformly_extend e hd c).continuous
  have eq x : g (i x) = f x := (e.isDenseInducing hd).extend_eq c.continuous x
  exact ⟨g, fun x => hd.induction_on x
    (isClosed_eq cg.norm (continuous_norm.rpow_const (fun _ => .inr hr.le)))
    (fun y => by rw [eq, h, isom.norm_map_of_map_zero (map_zero _) y]), eq⟩

variable [IsUltrametricDist L] [IsAlgClosed L]
variable [CompleteSpace K] [IsUltrametricDist K]

lemma extend_alg (hn : ∃ x : K, 1 < ‖x‖)
    (F : Type*) [NormedField F] [Algebra K F] [Algebra.IsAlgebraic K F]
    (hi : ∀ x, ‖algebraMap K F x‖ = ‖x‖) :
    ∃ g : F →+* L, Scales r g ∧ ∀ x, g (algebraMap K F x) = f x := by
  let : NontriviallyNormedField K := ⟨hn⟩
  let := f.toAlgebra
  let g : F →ₐ[K] L := IsAlgClosed.lift
  let a : AbsoluteValue F ℝ := ⟨⟨_, norm_mul⟩, norm_nonneg, fun _ => norm_eq_zero, norm_add_le⟩
  let b : AbsoluteValue F ℝ := {
    toFun := fun x => ‖g x‖ ^ r⁻¹
    map_mul' := fun x y => by rw [map_mul, norm_mul, Real.mul_rpow (by positivity) (by positivity)]
    nonneg' := by intro; positivity
    eq_zero' := fun x => by
      by_cases hx : x = 0
      · simp [hx, Real.zero_rpow (inv_ne_zero hr.ne')]
      · have hp : 0 < ‖g x‖ := norm_pos_iff.mpr (by simpa)
        exact iff_of_false (Real.rpow_pos_of_pos hp _).ne' hx
    add_le' := fun x y => by
      rw [map_add]
      rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max (g x) (g y)) with h|h
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (by positivity) h (by positivity))
          (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow (by positivity) h (by positivity))
  }
  have ext x : g (algebraMap K F x) = f x := g.commutes x
  have hb x : b (algebraMap K F x) = ‖x‖ := by
    change ‖g _‖ ^ r⁻¹ = _
    rw [ext, h, Real.rpow_rpow_inv (by positivity) hr.ne']
  refine ⟨g.toRingHom, fun x => ?_, ext⟩
  have eq : ‖g x‖ ^ r⁻¹ = ‖x‖ :=
    (spectralNorm_unique_field_norm_ext hb x).trans
      (spectralNorm_unique_field_norm_ext (f := a) hi x).symm
  change ‖g _‖ = _
  rw [← eq, Real.rpow_inv_rpow (by positivity) hr.ne']

end Scales
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune
