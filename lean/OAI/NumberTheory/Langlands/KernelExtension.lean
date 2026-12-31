module

public import OAI.NumberTheory.Langlands.KernelDefs
public import OAI.NumberTheory.Langlands.UpperRam.RamExtension
import OAI.MeasureTheory.Langlands.OpenSubgroupHaar
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure
import OAI.NumberTheory.Langlands.WeilDegree.RegProbability
import OAI.NumberTheory.Langlands.SU2.PoissonTransform

/-!
# Finite kernel under extension
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open WeilDegree UpperRam
open _root_.MeasureTheory Topology Set
open scoped Pointwise ENNReal

lemma WeilDegree.degHaar_eq_map {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
    [MeasurableSpace W] [BorelSpace W] (x : W) :
    degHaar W (deg x) = (subHaar (inertia W)).map (x * ·) := by
  let y := frob W ^ deg x
  have h : y⁻¹ * x ∈ inertia W := by simp [y]
  unfold degHaar
  conv_lhs => rw [← map_mul_subHaar h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext; simp [y, mul_assoc]

namespace UpperRam.Extension
variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W'] [UpperRam W']
variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace W'] [BorelSpace W']

variable {f : W' →ₜ* W} {g : ℝ ≃o ℝ} {e δ : ℕ} (h : Extension f g e δ)

include h

lemma map_subHaar_ram (r : ℝ) :
    (subHaar (ram (g r))).map f =
      ramIndex f r • (subHaar (ram r)).restrict (range f) := by
  rw [map_subHaar _ (compact_ram _ _), ← h.comap_ram, Subgroup.map_comap_eq,
    inf_comm, subHaar_inf (compact_ram _ _) h.isOpenEmbedding.isOpen_range]
  rfl

lemma map_degHaar (n : ℤ) :
    (degHaar W' n).map f =
      e • (degHaar W (h.compatible.d * n)).restrict (range f) := by
  obtain ⟨x,rfl⟩ := deg_surjective (W := W') n
  have eq : f ∘ (x * ·) = (f x * ·) ∘ f := by ext; simp
  have hi := h.map_subHaar_ram 0
  rw [h.zero, ram_zero, h.ramIndex_zero, ram_zero] at hi
  have he : (f.toMonoidHom x * ·) ⁻¹' (range f) = range f :=
    Set.ext fun _ => f.toMonoidHom.range.mul_mem_cancel_left ⟨x,rfl⟩
  rw [degHaar_eq_map, Measure.map_map (by fun_prop) (by fun_prop), eq,
      ← Measure.map_map (by fun_prop) (by fun_prop), hi, Measure.map_smul _ (by fun_prop),
      ← h.compatible.deg_eq, degHaar_eq_map,
      Measure.restrict_map (by fun_prop) h.isOpenEmbedding.isOpen_range.measurableSet, he]
  rfl

lemma map_regSlice (m : ℕ) :
    (regSlice W' m).map (Prod.map f id) =
      e • (regSlice W (h.compatible.d * m)).restrict (range f ×ˢ univ) := by
  have ht : (↑(h.compatible.d * m) : ℝ) * Real.log (q W) = m * Real.log (q W') := by
    rw [h.compatible.q_eq, Nat.cast_pow, Real.log_pow, Nat.cast_mul]; ring
  have hr : Real.exp (-(m * Real.log (q W')) / 2) ∈ Icc 0 1 := by
    have : 0 < Real.log (q W') := Real.log_pos (by exact_mod_cast one_lt_q)
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      rw [neg_div, neg_nonpos]; positivity)⟩
  have := SU2.probability_poissonMeasure hr
  rw [regSlice, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_id, h.map_degHaar, Measure.prod_smul_left,
      Measure.restrict_prod_eq_prod_univ, regSlice, ht, Nat.cast_mul]

variable [LocallyCompactSpace W] [SecondCountableTopology W] [T2Space W]
  [LocallyCompactSpace W'] [SecondCountableTopology W'] [T2Space W']

lemma map_wildMeasure :
    (wildMeasure W').map f = e • (wildMeasure W).restrict (range f) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, Measure.restrict_apply hs,
      wildMeasure_apply _ (hs.preimage (by fun_prop)),
      wildMeasure_apply _ (hs.inter h.isOpenEmbedding.isOpen_range.measurableSet),
      h.lintegral_change (fun r => subHaar (ram r) (f ⁻¹' s)),
      nsmul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← Measure.map_apply (by fun_prop) hs, h.map_subHaar_ram, Measure.smul_apply,
      Measure.restrict_apply hs, nsmul_eq_mul, ← mul_assoc,
      ENNReal.div_mul_cancel (by exact_mod_cast (h.ramIndex_pos _).ne') (by simp)]

lemma map_kernelSlice (m : ℕ) :
    (kernelSlice W' m).map (Prod.map f id) =
      e • (kernelSlice W (h.compatible.d * m)).restrict (range f ×ˢ univ) := by
  rw [kernelSlice, kernelSlice, Measure.map_add _ _ (by fun_prop), h.map_regSlice,
    Measure.restrict_add, smul_add]
  congr 1
  simp only [mul_eq_zero, h.compatible.d_pos.ne', false_or]
  split
  · rw [Measure.map_map (by fun_prop) (by fun_prop),
        show Prod.map f id ∘ (fun x => (x,(1 : SU2))) = (fun x => (x,1)) ∘ f from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), h.map_wildMeasure,
        Measure.map_smul _ (by fun_prop), Measure.restrict_map (by fun_prop)
          (h.isOpenEmbedding.isOpen_range.measurableSet.prod MeasurableSet.univ)]
    simp
  · simp

omit [LocallyCompactSpace W'] [SecondCountableTopology W'] [T2Space W']
    [MeasurableSpace W'] [BorelSpace W'] in
lemma outside_kernelSlice :
    (e : ℝ≥0∞) * kernelSlice W 0 ((range f)ᶜ ×ˢ univ) = δ := by
  have hp : IsProbabilityMeasure (SU2.poissonMeasure 1) :=
    SU2.probability_poissonMeasure (by simp)
  have hs := h.isOpenEmbedding.isOpen_range.measurableSet.compl
  have hr (r : ℝ) : subHaar (ram r) (range f)ᶜ = 1 - (ramIndex f r : ℝ≥0∞)⁻¹ := by
    have := prob_subHaar (compact_ram W r)
    rw [measure_compl h.isOpenEmbedding.isOpen_range.measurableSet (by finiteness),
      measure_univ]
    congr 1
    exact subHaar_of_isOpen (K := f.toMonoidHom.range) (compact_ram W r)
      h.isOpenEmbedding.isOpen_range
  rw [kernelSlice, ite_eq_left rfl, Measure.add_apply, regSlice, Measure.map_apply (by fun_prop)
    (hs.prod MeasurableSet.univ),
    show (fun w => (w,(1:SU2))) ⁻¹' _ = (range f)ᶜ by ext; simp,
    wildMeasure_apply _ hs]
  simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, Real.exp_zero, hr]
  rw [Measure.prod_prod, measure_univ, mul_one, degHaar, zpow_zero]
  simp only [one_mul, Measure.map_id']
  rw [← ram_zero, hr, h.ramIndex_zero]
  exact h.different_enn
