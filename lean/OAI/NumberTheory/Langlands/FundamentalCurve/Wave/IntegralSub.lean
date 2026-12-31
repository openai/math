module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Integral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FreqSub
import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-!
# Integrality after restriction
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open _root_.MeasureTheory
open scoped ENNReal

variable {K : Type*} [Group K] [TopologicalSpace K]

private def EnatAtoms (μ : Measure ℝ) : Prop :=
  ∀ t : ℝ, μ {t} ∈ ENat.toENNRealRingHom.rangeS

private lemma atoms_sum {ι : Type*} {μ : ι → Measure ℝ} (h : ∀ i, EnatAtoms (μ i)) :
    EnatAtoms (Measure.sum μ) := by
  intro t
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  exact (isCompact_range ENat.continuous_toENNReal).isClosed.mem_of_tendsto
    ENNReal.summable.hasSum (Filter.Eventually.of_forall
      fun _ ↦ ENat.toENNRealRingHom.rangeS.sum_mem fun i _ ↦ h i t)

private lemma atoms_smul {μ : Measure ℝ} (n : ℕ) (h : EnatAtoms μ) :
    EnatAtoms (n • μ) := by
  intro t
  rw [Measure.smul_apply, nsmul_eq_mul]
  exact ENat.toENNRealRingHom.rangeS.mul_mem (natCast_mem _ _) (h t)

private lemma atoms_combine {Z : UDual K → Measure ℝ} (h : ∀ ρ, EnatAtoms (Z ρ))
    (X : URep.Class (TimeGroup K)) : EnatAtoms (combine Z X) := by
  apply atoms_sum
  intro m
  apply atoms_smul
  intro t
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      show (· - m.2) ⁻¹' {t} = {t + m.2} by ext; simp [sub_eq_iff_eq_add]]
  exact h _ _

variable [MeasurableSpace K] [Wave K] [Integral K]

private lemma atoms_freq (ρ : UDual K) : EnatAtoms (freq ρ) := by
  intro t
  obtain ⟨_, h⟩ := Integral.exists_nat ρ t
  rw [h]
  exact natCast_mem _ _

private lemma EnatAtoms.nat {μ : Measure ℝ} (h : EnatAtoms μ) (t : ℝ) (ht : μ {t} ≠ ⊤) :
    ∃ n : ℕ, μ {t} = n := by
  obtain ⟨(n : ℕ∞), hn⟩ := h t
  change ↑n = μ {t} at hn
  rw [← hn] at ht ⊢
  lift n to ℕ using (ENat.toENNReal_ne_top.mp ht)
  exact ⟨n, rfl⟩

public lemma freqTime_nat (X : URep.Class (TimeGroup K)) (t : ℝ)
    (ht : freqTime X {t} ≠ ⊤) : ∃ n : ℕ, freqTime X {t} = n :=
  (atoms_combine atoms_freq X).nat t ht

public lemma freqSub_nat (B : OpenSubgroup K) (X : URep.Class (TimeGroup B)) (t : ℝ)
    (ht : freqSub B X {t} ≠ ⊤) : ∃ n : ℕ, freqSub B X {t} = n := by
  refine EnatAtoms.nat (atoms_combine ?_ X) t ht
  exact fun _ ↦ atoms_sum fun ρ ↦ atoms_smul _ (atoms_freq ρ)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
