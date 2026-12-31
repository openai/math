module

public import OAI.NumberTheory.Langlands.Calibration.Posed
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ignited
public import OAI.NumberTheory.Langlands.Price.Chart
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.Price.Complete

/-! # Qualifying a fast-probe component by actual representation -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Calibration Law

variable {C : TriCat.{0}} {P Q : Price C}

theorem disp_iff {d : ℝ} :
    P.Disp Q d ↔
    ((∀ p X, P.High (p+d) X → Q.High p X) ∧
      (∀ p X, Q.High (p+d) X → P.High p X)) := by
  refine ⟨fun h => ⟨fun p X hp => by simpa using h.high hp,
    fun p X hp => by simpa using h.symm.high hp⟩, ?_⟩
  intro h
  exact ⟨fun p X hp => h.1 _ _ (by simpa using hp),
    fun p X hp => Price.high_imp_iff_low_imp.mp (h.2 p) X hp⟩

theorem complete_of_disp {ε} (cp : P.Complete) (d : P.Disp Q ε)
    (m : ∀ X, Q.mass X ≤ 2 * P.mass X ∧ P.mass X ≤ 2 * Q.mass X) : Q.Complete := by
  exact cp.of_mapBounded
    ⟨⟨_, d.sends⟩, ⟨_, fun X => (m X).1⟩⟩
    ⟨⟨_, d.symm.sends⟩, ⟨_, fun X => (m X).2⟩⟩

/-- The extra condition in `IgnitedPlus` puts the deformation in the chart. -/
theorem in_chart (cp : P.Complete) (d : P.Disp Q (1 / 100)) (h : P.Error Q.Z (1 / 100)) :
    P.Chart Q.Z ∧ P.deform Q.Z = Q := by
  have := Price.deformation_closed
  have w : P.Chart Q.Z := ⟨cp, Q.isCharge, _, by norm_num, by norm_num, h⟩
  exact ⟨w, w.unique rfl (d.mono (by norm_num))⟩

variable [Serre.Available.{0}] {A : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [AllLengths A] [QLinear A]
  {S : ActionA C.ac A}

/-- At a complete starting price, ignition amounts to taking real charge
of some complete price satisfying the displacement and mass ratio conditions
of `pair:rank` with a compatibly represented floor. -/
theorem ignited_iff (cp : P.Complete) (seed : HasSeed A) (χ : C → ℝ) :
    Ignited S P χ ↔
      ∃ Q : Price C, Q.Complete ∧
        ((∀ p X, P.High (p + 1 / 100) X → Q.High p X) ∧
          (∀ p X, Q.High (p + 1 / 100) X → P.High p X)) ∧
        (∀ X, Q.mass X ≤ 2 * P.mass X ∧ P.mass X ≤ 2 * Q.mass X) ∧
        Posed S (Q.r (0 - 1 / 2)) ∧
        ∀ X, (Q.Z X).re = χ X := by
  simp_rw [← disp_iff, ← floor_probe_iff seed]
  refine ⟨?_, fun ⟨Q, _, w⟩ => ⟨Q, w⟩⟩
  rintro ⟨Q, d, m, w⟩
  refine ⟨Q, ?_, d, m, w⟩
  exact complete_of_disp cp d m

omit [AllLengths A] [Tensor A] [TensorMeasured A] in
theorem q_step {I : Type} (U : UFrame I) : QLinear (Step U A) := inferInstance

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
