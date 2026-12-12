module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FrameChoices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison

/-!
# Moving the grid

Estimates G10b. Moving a frame by individual tick shifts, and integral changes
of coordinates on complex wires. Statements in the shifted interval including
band resolution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

section

variable {Ω : Type}

/-- Gaussian integer. -/
def HasIntegralCoordinates (z : ℂ) : Prop := (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b)

/-- Unimodular Gaussian-integer wire matrix. -/
def GaussianUnimodular {I : Type} [Fintype I] [DecidableEq I] (g : Matrix I I ℂ) : Prop :=
  IsUnit g ∧ ∀ i j, HasIntegralCoordinates (g i j) ∧ HasIntegralCoordinates (g⁻¹ i j)

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm}

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Shift the frame by radix powers on wires. -/
def cart (d : Ω → I → ℤ) (ω : Ω) : Matrix I I ℂ :=
  scaleD fun i => tick (d ω i)

/-- The position change budget for each wire. -/
def Allowance (B : Batch Ω) (d : Ω → I → ℤ) (L : ℝ) : Prop :=
  ∀ i, -algebraMap ℝ _ L ≤ rung B.toScale (fun ω => d ω i) ∧
    rung B.toScale (fun ω => d ω i) ≤ algebraMap ℝ _ L

namespace Station

variable (S : Station B t)

/-- Wide enough for direct readings in this chart. -/
def Window (L : ℝ) (H : Ω → Region) : Prop :=
  floorR B H ≤ -algebraMap ℝ _ (Grid.radius S.N + L) ∧
  algebraMap ℝ _ (Grid.radius S.N + L) ≤ ceilR B H

/-- Measurements through one window. -/
structure Freight (d : Ω → I → ℤ) (H : Ω → Region) : Prop where
  /-- The moved endpoints retain their length difference. Use the
  interval rules to read the metric and lattice through restriction. -/
  resolved : ((S.bottom I).wire (cart d)).Resolved ((S.top I).wire (cart d)) H
  /-- StateSpace and band displacements agree within, under a gate tempered in the
  moving frame. To compute the second point from the band residue directly
  when the gate is also integral unimodular, see the `gate` rule below. -/
  read {x : ComplexBand B t I}
    (hx : x ∈ Set.Icc ((S.bottom I).wire (cart d)) ((S.top I).wire (cart d)))
    {g : Ω → Matrix I I ℂ}
    (hg : Clear S.K (matrixGerm B.U (fun ω => (cart d ω)⁻¹ * g ω * cart d ω))) :
    x.sq (x.wire g) = (x.onBand H).sq ((x.wire g).onBand H)
  pure (X : S.AdaptedOrientations I) : ((X.total.wire (cart d)).onBand H).PureOn t.l t.u
  /-- G5. Divide by cap width for signal size. -/
  size : ((S.bottom I).wire (cart d)).gain H =
    algebraMap ℝ _ t.width * ∑ i, 2 * (ceilR B H + rung B.toScale (fun ω => d ω i) - S.N)

structure BandTransport (d : Ω → I → ℤ) (L : ℝ) : Prop where
  cart_unit (ω) : IsUnit (cart d ω)
  freight ⦃H⦄ : S.Window L H → S.Freight d H
  warm {x : ComplexBand B t I} (hx : (S.bottom I).wire (cart d) ≤ x) {H : Ω → Region}
    (high : algebraMap ℝ _ (Grid.radius S.N + L) ≤ floorR B H) :
    x.onBand H = Obj.anchor _ _ t.u

end Station

end

/-- Estimates G10b. Any pitched grid correctly marked at the center.
`gate` for all pad classes (not depending on the grid): changing
Gaussian-integral coordinates by g, i.e., transporting x by `wire g`,
transports the band residue by the corresponding label automorphism.
On our label convention (real part of bilinear pairing), the label
change is the complex inverse transpose, written in paired real coordinates. -/
class GridTransportLaws : Prop extends Arena.Facts where
  gate [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch]
    {I : Type} [Fintype I] [DecidableEq I]
    (g : Ω → Matrix I I ℂ) (hg : ∀ ω, GaussianUnimodular (g ω)) :
    ∃ (m : Ω → Matrix (I × Bool) (I × Bool) ℤ) (hm : ∀ ω, IsUnit (m ω).det),
      (∀ ω, (m ω).map Int.cast = realify (((g ω)⁻¹)ᵀ)) ∧
      ∀ (t : Therm) (x : ComplexBand B t I) (H : Ω → Region),
        (x.wire g).onBand H =
          (x.onBand H).relabel (fun ω => ((H ω).aut (hm ω)).toEquiv)
  porter [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t}
    {S : Station B t} {P σ} (h : S.Pitched P σ)
    (step : (S.W.node (0,0)).StepAt 0)
    {I : Type} [Fintype I] [DecidableEq I]
    (d : Ω → I → ℤ) (L : ℝ) (hd : Allowance B d L) : S.BandTransport d L

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
