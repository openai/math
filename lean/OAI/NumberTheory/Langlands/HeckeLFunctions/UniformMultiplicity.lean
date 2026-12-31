module

public import OAI.NumberTheory.Langlands.HarmonicLaw
public import OAI.NumberTheory.Langlands.UDual.FlowCasimir
import OAI.NumberTheory.Langlands.CountFreq
import OAI.NumberTheory.Langlands.CasimirDual
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# P3 prop:uniform (and P6 ze:uniform)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] [EulerBounds K] [UniformLaw K]
  (H : HilbRep (TimeGroup K)) [HarmonicLaw H]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] (π : ZF K ι →ₜ* G)

/-- P3 prop:uniform; valid for any compact Lie group and any continuous map into it
from `ZF`, not necessarily a quotient of the compact part. -/
theorem uniform_multiplicity :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (X : URep (ZF K ι)),
      X.cl = ρ.val.comp π →
      ∀ (T : ℝ) (s : Finset ℝ), (∀ t ∈ s, |t - T| ≤ 1) →
      (∑ t ∈ s, (H.twistedMult (KF K ι) X t : ℝ)) ≤
        C * ρ.dim * Real.log (2 + ρ.casimir + |T|) := by
  obtain ⟨C,hC,h⟩ := spectrum_level π
  refine ⟨C,hC, fun ρ X hx => ?_⟩
  specialize h ρ.dual
  rw [ρ.casimir_dual, ρ.dim_dual, ρ.val_dual, URep.Class.comp_dual, ← hx] at h
  exact h _ (HarmonicLaw.spectrum X)

/-- Variant with any basis of the Lie algebra and any eigenvalue of the corresponding
positive Laplacian. (Such an eigenvalue always exists, cf. `UDual.exists_eigen`.) -/
theorem uniform_multiplicity_basis {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (LieAlg G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (X : URep (ZF K ι)) (c : ℝ),
      X.cl = ρ.val.comp π →
      ρ.Eigen b c →
      ∀ (T : ℝ) (s : Finset ℝ), (∀ t ∈ s, |t - T| ≤ 1) →
      (∑ t ∈ s, (H.twistedMult (KF K ι) X t : ℝ)) ≤
        C * ρ.dim * Real.log (2 + c + |T|) := by
  obtain ⟨C,hC,h⟩ := uniform_multiplicity H π
  obtain ⟨B,hB,k⟩ := UDual.log_casimir_le_of_eigen b
  refine ⟨C*B, mul_nonneg hC hB, fun ρ X c hx hc T s hs => (h ρ X hx T s hs).trans ?_⟩
  rw [mul_right_comm C B, mul_assoc _ B]
  exact mul_le_mul_of_nonneg_left (k ρ c hc T) (mul_nonneg hC (Nat.cast_nonneg _))

omit [EulerBounds K] in
/-- First estimate of P6 ze:uniform (in X notation). -/
theorem uniform_log_conductor :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : UDual G),
      Real.log (ρ.val.comp π).dual.euler.conductor ≤ C * ρ.dim := by
  obtain ⟨C,hC,h⟩ := UniformLaw.bound π
  exact ⟨C,hC, fun ρ => by
    simpa only [UDual.dim_dual, UDual.val_dual, URep.Class.comp_dual] using (h ρ.dual).1⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions
