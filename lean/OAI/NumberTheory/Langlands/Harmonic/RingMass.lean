module

public import OAI.NumberTheory.Langlands.FromWave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassLaws
import OAI.NumberTheory.Langlands.FlowScalar
import OAI.NumberTheory.Langlands.Mass
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.HarmonicDense

/-!
# P3 ring:mass
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open FundamentalCurve Wave HeckeLFunctions EulerData _root_.MeasureTheory Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K] [MeasurableSpace K] [Wave K]
    [CharacterLaw K] [FieldLaws K] [EulerBounds K]
    (H : Harmonic K) [MassLaws H]

/-- Multiplicity of `exp(itx)` in the normalized right time action on
the K-invariants. -/
abbrev scalarMult : ℝ → ℕ := H.toHilbRep.flow.lineDim 0

theorem ring_mass :
    (∀ t, FiniteDimensional ℂ (H.toHilbRep.flow.lineSpace 0 t)) ∧
    (∀ A : ℝ, ∃ (T : ℝ) (s : Finset ℝ), ↑s ⊆ Icc T (T+1) ∧
      A < ∑ t ∈ s, (H.scalarMult t : ℝ)) ∧
    Set.Infinite {t | 0 < H.scalarMult t} := by
  let B := KF K (.id ℚ)
  let E : URep.Class (ZF K (.id ℚ)) := 1
  let Z := freqSub B E.dual
  have hm t := scalarMass_sub H B (ZF.subtype_surjective K _) t
  have he (t) : Z.real {t} = H.scalarMult t := by
    dsimp [Z,E]
    rw [URep.Class.dual_one, Measure.real, ← (hm t).eq_mass, ENNReal.toReal_natCast]
    rfl
  have h := hasFreq E
  have hp := EulerBounds.countParams E
  have hs : 0 < E.euler.shifts.card := by
    rw [EulerBounds.shifts_card]
    simp [E]
  refine ⟨fun t => (hm t).finite, fun A => ?_, ?_⟩
  · obtain ⟨T,s,hs,hA⟩ := h.mass_atoms hp hs A
    exact ⟨T,s,hs, by simp_rw [← he]; exact hA⟩
  · refine (h.infinite_atoms hp hs).mono ?_
    intro t ht
    change 0 < Z.real _ at ht
    rw [he, Nat.cast_pos] at ht
    exact ht

theorem infinite_field : ¬FiniteDimensional ℂ H.toHilbRep.field := by
  let V := H.toHilbRep.flow
  change ¬FiniteDimensional ℂ V
  intro hfin
  have hw : V.HasWeight 0 := by
    intro x v
    rw [zero_mul, Real.exp_zero, one_mul]
    exact H.unitary (x⁻¹,1) v.val
  let S := {t | 0 < H.scalarMult t}
  have hi : iSupIndep (fun t : S => V.lineSpace 0 t) :=
    hw.orthogonal.independent.comp Subtype.val_injective
  have (t : S) : Nontrivial (V.lineSpace 0 t) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) t.2
  choose v hv using fun t : S => exists_ne (0 : V.lineSpace 0 t)
  have h := hi.linearIndependent _ (v := fun t => (v t).val) (fun t => (v t).2)
    (fun t h => hv t (Subtype.ext h))
  exact H.ring_mass.2.2 h.finite

end OAI.NumberTheory.Langlands.Harmonic
