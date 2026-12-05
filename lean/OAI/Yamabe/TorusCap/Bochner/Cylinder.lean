module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.FramedBundle.Sections
public import OAI.Yamabe.Dirac.Operator
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-! Dirac in tubular frame and physical vectors. -/

set_option autoImplicit false

noncomputable section

namespace Yamabe.TorusCap.Bochner.KernelIdentity

open Yamabe Manifolds Monopole Dirac Boundary.Collar
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
include E

variable
  {S T : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {ρ : SpinGaugeGroup →G (S ≃L[ℝ] S)} {τ : SpinGaugeGroup →G (T ≃L[ℝ] T)}
  {σ : E4 →L[ℝ] S →L[ℝ] T}

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X} {A : Connection X SpinGaugeGroup}

/-- Frame coefficient of a covariant derivative along a physical vector. -/
@[expose] public def colD
    (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) (ρ : SpinGaugeGroup →G (S ≃L[ℝ] S))
    (A : Connection X SpinGaugeGroup) (u : X → S) (z : Cyl) (i : Fin 4) : S :=
  (ρ (B.frame z)).symm
    ((B.bundle.push ρ).covariantDerivative (Connection.push ρ A) u (t z) (diffWithin t t.domain z (Hexagonal.col i)))

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- Contraction in the physical frame. -/
public theorem rep_op (hs : EquivariantSymbol SpinGaugeGroup.rotRep ρ τ σ)
    (h : CollarCompatible t B q)
    (A : Connection X SpinGaugeGroup) (u : X → S) (z : Cyl) (hz : z ∈ t.domain) :
    (B.push τ).inTubeFrame t (operator σ q.solderForm ρ B.bundle A u) z =
      ∑ i : Fin 4, σ (E4.basis i) (colD t B ρ A u z i) := by
  let k := B.frame z
  let R := SpinGaugeGroup.rotRep k
  have hR : IsGramIso (Gram.std E4) (Gram.std E4) R.toContinuousLinearMap :=
    ⟨ContinuousLinearMap.isInvertible_equiv, hs.orth k⟩
  apply (τ k).injective
  change τ k ((τ k).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, operator, operatorWithin, contract_apply,
    contractSymbol_frame ((IsGramFrame.std E4.basis).map hR), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hs.equiv]
  congr 1
  have hi : (q.solderForm (t z)).IsInvertible :=
    (h.validEquation.solder _ (Set.mem_univ _)).2.self_of_nhdsWithin (Set.mem_insert _ _)
  have hw := h.equation_on_collar.theta z hz (Hexagonal.col i)
  rw [Hexagonal.frameL_col] at hw
  let delta := (B.bundle.push ρ).covariantDerivative (Connection.push ρ A) u (t z)
  change delta ((q.solderForm (t z)).inverse _) =
    ρ k ((ρ k).symm (delta (diffWithin t t.domain z (Hexagonal.col i))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg delta (by rw [← hi.inverse_apply_self (diffWithin _ _ _ _), hw]; rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ S] in
public theorem smoothWithinAt_rep (h : CollarCompatible t B q)
    {u : X → S} (hu : (B.bundle.push ρ).SmoothSection 1 u)
    (z : Cyl) (hz : z ∈ t.domain) :
    SmoothWithin 1 ((B.push ρ).inTubeFrame t u) t.domain z := by
  exact (Bundle.SmoothSectionWithin.pull (hu (t z)) ((h.tube.smoothOn z hz).of_le le_top)
    (Set.mapsTo_univ _ _)).coord (((h.bundle.push ρ).smooth_frame z hz).of_le le_top)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem colD_eq (h : CollarCompatible t B q)
    {u : X → S} (hu : (B.bundle.push ρ).SmoothSection 1 u)
    (A : Connection X SpinGaugeGroup) (z : Cyl) (hz : z ∈ t.domain) (i : Fin 4) :
    colD t B ρ A u z i =
      diffWithin ((B.push ρ).inTubeFrame t u) t.domain z (Hexagonal.col i) +
        ρ.dLie ((B.bundle.pull t.embedding).potentialWithin B.frame (Connection.pullWithin t.embedding t.domain A)
          t.domain z (Hexagonal.col i)) ((B.push ρ).inTubeFrame t u z) := by
  have ht : SmoothWithin 1 t.embedding t.domain z := (h.tube.smoothOn z hz).of_le le_top
  have hu' : (B.bundle.push ρ).SmoothSectionWithin 1 u Set.univ (t z) := hu _
  have hB := h.bundle.push ρ
  have hf : ((B.bundle.push ρ).pull t.embedding).SmoothFrameWithin 1 (ρ ∘ B.frame) t.domain z :=
    (hB.smooth_frame z hz).of_le le_top
  have hpot := Bundle.covariantDerivativeWithin_potentialWithin (A := Connection.pullWithin t.embedding t.domain (Connection.push ρ A))
    hz t.uniqueDiffOnLeaves_domain (show ((B.bundle.push ρ).pull t.embedding).frame z z = 1 from hB.regular_bundle.self (t z))
    hf (hu'.pull ht (Set.mapsTo_univ _ _))
  rw [Bundle.covariantDerivativeWithin_pullWithin hz t.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ ht (Set.mapsTo_univ _ _) hu',
    Bundle.one_covariantDerivativeWithin, Connection.pullWithin_push] at hpot
  have hp := Bundle.potentialWithin_push ρ hz t.uniqueDiffOnLeaves_domain ((h.bundle.smooth_frame z hz).of_le le_top)
    (Connection.pullWithin t.embedding t.domain A)
  change ((B.bundle.push ρ).pull t.embedding).potentialWithin _ _ _ _ = _ at hp
  rw [hp] at hpot
  exact congrArg (fun c => c (Hexagonal.col i)) hpot.symm

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem _root_.OAI.Yamabe.TorusCap.Bochner.rep_op_flat (hs : EquivariantSymbol SpinGaugeGroup.rotRep ρ τ σ)
    (h : CollarCompatible t B q)
    {u : X → S} (hu : (B.bundle.push ρ).SmoothSection 1 u)
    (z : Cyl) (hz : z ∈ t.domain)
    (hflat : (B.bundle.pull t.embedding).potentialWithin B.frame (Connection.pullWithin t.embedding t.domain A) t.domain z = 0) :
    (B.push τ).inTubeFrame t (operator σ q.solderForm ρ B.bundle A u) z =
    ∑ i : Fin 4, σ (E4.basis i) (diffWithin ((B.push ρ).inTubeFrame t u) t.domain z (Hexagonal.col i)) := by
  rw [rep_op hs h A u z hz]
  simp only [colD_eq h hu A z hz, hflat, zero_apply, map_zero, add_zero]

end Yamabe.TorusCap.Bochner.KernelIdentity

end

end OAI
