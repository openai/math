module

public import OAI.Yamabe.TorusCap.DegreeGluing.Definitions
public import OAI.Yamabe.Localization.ExteriorConditions
import OAI.Yamabe.TorusCap.Cigar.TransmissionIdentities

/-!
# Translation to localization

Relate solutions of the boundary problems to the guarded solutions
appearing in localization.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap.DegreeGluing
open Manifolds Monopole Gauge Cigar

/-- Expand the equation of a transmission problem into its components. -/
theorem mem_txSol_iff {E C : InteriorProblem traceAction} {t : TorusAngles} {h : ℝ}
    {U : Set (E.Configurations × C.Configurations)} {z : E.Configurations × C.Configurations} :
    z ∈ transmissionSolutions t E C h U ↔
      z ∈ U ∧ E.equation z.1 = 0 ∧ C.equation z.2 = 0 ∧ transmissionRow t h (E.traceMap z.1, C.traceMap z.2) = 0 := by
  change z ∈ U ∧ ((E.equation z.1, C.equation z.2), transmissionRow t h (E.traceMap z.1, C.traceMap z.2)) = ((0, 0), 0) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, and_assoc]

variable {s : CountTransfer} {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} [Fact (e.bundle.Regular ⊤)]
variable {ρ : ℝ} {t : TorusAngles}

/-- Identify the admitted set of the exterior problem. -/
theorem admitted_iff {x : (outside s e).Configurations} :
    (outsideData s e ρ).Admitted t x ↔ Localization.Seam.ExteriorSolution s e ρ t x := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, h₄⟩
  · intro h
    exact ⟨h.memAlcove, h.strictBounds, h.sol, h.seam⟩

/-- Identify the solution set of the transmission problem. -/
theorem transmission_iff {p : FillingSide} {h : ℝ}
    {z : (outside s e).Configurations × (capAt (s.slope p) t).Configurations}
    (hh : h ∈ Set.Icc 0 1) :
    z ∈ transmissionSolutions t (outside s e) (capAt (s.slope p) t) h (transmissionDomain s e ρ p t) ↔
      Localization.Seam.TransmissionSolution s e ρ p t h z.1 z.2 := by
  rw [mem_txSol_iff, transmissionRow_eq_zero]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨hh, h₁, h₂, h₃, h₄⟩
  · intro h
    exact ⟨h.strictBounds, h.solvesExterior, h.solvesCap, h.seam⟩

end Yamabe.TorusCap.DegreeGluing

end

end

end OAI
