module

public import OAI.NumberTheory.Transcendence.PeriodSystems.AdelicTransport
public import OAI.NumberTheory.Transcendence.PeriodSystems.LocalPresentations
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CellRecipe
public import OAI.NumberTheory.Transcendence.IteratedPeriods.EtaleComparisonMatch
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricSystems
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConjugateSystems
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-! # Compatibility of framed period systems and adelic transport -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry Matrix Groups Arch Arith.Local IteratedPeriods

variable {W : MarkedBase} {m : Type} [DecidableEq m] [Fintype m]
  {σ : GalC} {K : IntermediateField ℚ ℂ}

/-- An automorphism of the complex field defines a path between conjugate probe points. -/
def AffineProbe.conjugateEmbedding (P : AffineProbe W K) (v u : P.LiftedPoint)
    (h : ∀ a, σ (P.eval v a) = P.eval u a) :
    EtEmbedding (toGeomPt (W.complexPoints (P.lift v))) (toGeomPt (W.complexPoints (P.lift u))) where
  hom := σ.toRingHom
  comm := by
    change ((W.complexPoints (P.lift v)).map σ.toRingHom).hom = (W.complexPoints (P.lift u)).hom
    change (((W.coveringPoint (P.lift v)).val).map σ.toRingHom).hom =
      ((W.coveringPoint (P.lift u)).val).hom
    rw [P.coveringPoint v, P.coveringPoint u, ← Scheme.pt.pt_map]
    congr 2
    apply Sp.ptEquiv.injective
    change ((P.point v).pt.map σ.toRingHom).toRingHom = (P.point u).pt.toRingHom
    rw [Sp.toRingHom_map, Sol.toRingHom_pt, Sol.toRingHom_pt]
    exact RingHom.ext h

/-- Étale transport at each prime, via the standard embeddings into the complex field. -/
def AffineProbe.etaleComparisonMatrix (P : AffineProbe W K) (r : AdelicTransport W m)
    (v u : P.LiftedPoint) (h : ∀ a, σ (P.eval v a) = P.eval u a) (p : Nat.Primes) : GL m ℂ :=
  GeneralLinearGroup.map (stdEmb p) (r.transport p _ _ (P.conjugateEmbedding v u h).path)

/-- Designated frames admit Galois transport between conjugate points on each probe. -/
def FramedPeriodSystem.HasGaloisTransport (F : FramedPeriodSystem W m) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {X : P.Frame m}, F.IsFrame X →
    ∀ (v u : P.LiftedPoint) (σ : GalC), (∀ a, σ (P.eval v a) = P.eval u a) →
      IsConjugateRealization σ (X v) (X u)

/-- Geometric, Hodge-theoretic, and étale comparison conditions for an adelic realization. -/
structure HasCompatibleAdelicRealization (F : FramedPeriodSystem W m) (r : AdelicTransport W m) : Prop where
  valid : F.Valid
  agreesWithBetti : r.AgreesWithBetti F.toMarkedBettiData
  localPresentations {R} (h : SystemRecipe.IncludesClosedPairs R) : F.HasLocalPresentations R
  geometricSystem {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {X : P.Frame m} (p : F.IsFrame X)
      (v : P.LiftedPoint) (L : IntermediateField ℚ ℂ) (h : ∀ a, P.eval v a ∈ L) :
    GeometricSystem L ((X v).restrict L id)
  matchesEtale {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {X : P.Frame m} (p : F.IsFrame X)
      (v u : P.LiftedPoint) {σ : GalC} (h : ∀ a, σ (P.eval v a) = P.eval u a) :
    RSys.Matches σ (EtaleComparisonMatch σ) (X v) (X u) (P.etaleComparisonMatrix r v u h)

end OAI.NumberTheory.Transcendence.PeriodSystems
