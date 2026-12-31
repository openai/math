module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Calibration
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.Color
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetElementary
import OAI.NumberTheory.Langlands.LatticeModifications.AcyclicProof
import OAI.NumberTheory.Langlands.LatticeModifications.Classify
import OAI.NumberTheory.Langlands.LatticeModifications.CalibrateProof
import OAI.NumberTheory.Langlands.TeichSpan
import OAI.NumberTheory.Langlands.AG.QC.QSumRank
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.CylinderClosure

/-! # Jet calibration and orientation closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance] theorem jetAcyclicCtor : JetAcyclic p k n E := by
  exact jetAcyclic ..

@[scoped instance] theorem jetDigitIsoCtor : JetDigitIso p k n E := by
  exact isoJet.digitIso (isoJet.chartIso p k n E)

theorem jetWheel :
    JetOrientationLaws p k n E ∧ JetDigitLaw p k n E ∧ JetHomotopy p k n E := by
  have := chowField k p
  have qr {X : Space k} (M : E → QC X) (h : ∀ i, (M i).HasRank (n*n)) :
      (QC.qsum M).HasRank (gaugeDim n E) := by
    let := Fintype.ofFinite E
    simpa [gaugeDim,mul_comm,pow_two,Nat.card_eq_fintype_card] using
      (QC.HasRank.qsum (n := fun _ => n*n) h)
  have H : isoJet.Inputs p k n E := {
    one := isoJet.strong_one _ _ _ _ qr
    step := isoJet.homotopy_step _ _ _ _ qr
    chart := isoJet.chartIso p k n E
    ac := fun h => (@JetAcyclic.acyclic p _ k _ _ _ n E _ _ inferInstance inferInstance _ h).src
    span := teich.span
    zero := teich.zero }
  obtain ⟨D,h₁,h₂,h₃⟩ := isoJet.orientation_exists H
  exact jet_success p k n E ⟨D, fun {_} => ⟨h₁,h₃,h₂⟩⟩

@[scoped instance] theorem jetLaws : JetOrientationLaws p k n E :=
  (jetWheel ..).1

@[scoped instance] theorem digitLaw : JetDigitLaw p k n E :=
  (jetWheel ..).2.1

@[scoped instance] theorem jetHomotopyCtor : JetHomotopy p k n E :=
  (jetWheel ..).2.2

@[scoped instance] theorem jetCalibrationCtor : JetCalibration p k n E := by
  have := chowField k p
  exact isoJet.calibration
    (fun _ _ => isoJet.classifiable p k n E _)
    (fun _ h => (@JetAcyclic.acyclic p _ k _ _ _ n E _ _ inferInstance inferInstance _ h).src)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
