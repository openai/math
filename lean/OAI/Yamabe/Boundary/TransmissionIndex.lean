module
public import OAI.Yamabe.Dirac.SobolevOperators
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Analysis.Fredholm.Index
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Boundary.PoissonRate
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
import OAI.Yamabe.Boundary.TransmissionGluing

namespace OAI

/-!
# Index for elliptic boundary transmission
-/

set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Boundary.Transmission

open Manifolds Sobolev Dirac Monopole TorusCap.Boundary.Collar
open scoped Yamabe.NormedInstances

venues L EL
venues R ER
venues X EX

variable
  [DimensionLEFour EL] [CompactSpace L]
  [DimensionLEFour ER] [CompactSpace R]
  [DimensionLEFour EX] [CompactSpace X] [Boundaryless X]
  {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X}
  {AL : Connection L SpinGaugeGroup} {AR : Connection R SpinGaugeGroup} {AX : Connection X SpinGaugeGroup}
  {S T : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

omit [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R] [BorelSpace R] [MeasurableSpace X]
    [BorelSpace X] in
/-- Dirichlet Laplacian on the pieces, jointly Fredholm of index zero. -/
theorem laplace
    (r : CliffordAction SpinGaugeGroup.rotRep S T)
    (m : ℕ) [HighOrder m]
    (h : GluingCompatible g b q)
    (hL : b.left.bundle.SmoothConnection ⊤ AL) (hR : b.right.bundle.SmoothConnection ⊤ AR) :
    let DL := r.sobolevLaplacian m (leftEq g b.rotationBundle q).solderForm b.left.bundle AL
    let DR := r.sobolevLaplacian m (rightEq g b.rotationBundle q).solderForm b.right.bundle AR
    let trL := (b.left.push r.ρ).boundaryTrace g.leftTube (m+2)
    let trR := (b.right.push r.ρ).boundaryTrace g.rightTube (m+2)
    let M := (DL.prodMap DR).prod (trL.prodMap trR)
    M.IsFredholm ∧ M.index = 0 :=
  TransmissionIndex.laplace r m h hL hR

variable {I Z : Type}
  [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

omit [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R] [BorelSpace R] [MeasurableSpace X]
    [BorelSpace X] in
/-- Index criterion for Dirac with a boundary row B acting on traces.
If `(aL,aR)` parametrizes incoming data modulo compacts — witnessed by
the two principal boundary identities and Fredholm jump — and B is
Fredholm there, the problem is Fredholm and the index is the closed index
plus index of B on incoming data minus index of jump on incoming data. -/
theorem transmission
    (r : CliffordPair SpinGaugeGroup.rotRep S T)
    (m : ℕ) [HighOrder m]
    (h : GluingCompatible g b q)
    (hL : b.left.bundle.SmoothConnection ⊤ AL) (hR : b.right.bundle.SmoothConnection ⊤ AR)
    (hX : b.whole.bundle.SmoothConnection ⊤ AX)
    (B : Trace (m+1) S × Trace (m+1) S →L[ℝ] Z)
    (aL aR : I →L[ℝ] Trace (m+1) S)
    (principal :
      let σhat := bhat (fun i => (-r.ς (E4.basis 0)) ∘L r.σ (E4.basis i.succ)) (m+1)
      let ident := ContinuousLinearMap.id ℝ (Trace (m+1) S)
      IsCompactOperator ((ident + σhat) ∘L aL) ∧
      IsCompactOperator ((ident - σhat) ∘L aR))
    (jump : (aL - aR).IsFredholm)
    (test : (B ∘L aL.prod aR).IsFredholm) :
    let DL := r.sobolevOperator m (leftEq g b.rotationBundle q).solderForm b.left.bundle AL
    let DR := r.sobolevOperator m (rightEq g b.rotationBundle q).solderForm b.right.bundle AR
    let DX := r.sobolevOperator m q.solderForm b.whole.bundle AX
    let trL := (b.left.push r.ρ).boundaryTrace g.leftTube (m+1)
    let trR := (b.right.push r.ρ).boundaryTrace g.rightTube (m+1)
    let M := (DL.prodMap DR).prod (B ∘L trL.prodMap trR)
    M.IsFredholm ∧
      M.index = DX.index + (B ∘L aL.prod aR).index - (aL - aR).index :=
  TransmissionIndex.transmission r m h hL hR hX B aL aR principal jump test

end Yamabe.Boundary.Transmission

end

end OAI
