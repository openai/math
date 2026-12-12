module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemperatureLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Cold wire law

*Arithmetic estimates*, B.14 and immediate commentary. Arbitrary bins as switches;
both shifts in the callers' units. Compatible binary replication
(including empty and any number by iterating).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open ProbabilityTheory MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice

def normalBid (c a b r s : ℝ) :=
  ∫ x : ℝ, max (r + a * x) (s + b * x) ∂gaussianReal 0 c.toNNReal

def normalCall (v s : ℝ) :=
  ∫ x : ℝ, max (x - s) 0 ∂gaussianReal 0 v.toNNReal

variable {ι : Type} {m : ValuedScale ι}

/-- Formula for shifted switches (both the actual switch volume
in the cloud model, and the limit of the cold scored volumes).
Additional conclusions on the unshifted wires in the cloud
(centering and replication included). -/
structure Drift [OperatorBounds] (b : ColdModel m) (v : Tensor.Flat.Profile) : Prop where
  actual {X : Safe m} {c} (hc : X.HasRate c) (a u r s : Drop m)
    (d : Booth ((a.wire X).shift r.seq) ((u.wire X).shift s.seq)) :
    Tendsto (fun p => d.quoteAt p.1 (b.C.wheel p) 0)
      b.U (𝓝 (normalBid c a.lim u.lim r.lim s.lim))
  scored {X : Safe m} {c} (hc : X.HasRate c) (a u r s : Drop m)
    (d : Booth ((a.wire X).shift r.seq) ((u.wire X).shift s.seq)) :
    Tendsto (fun i => d.ice v i (b.side i) 0)
      m.U (𝓝 (normalBid c a.lim u.lim r.lim s.lim))
  normal {c} (hc : 0 ≤ c) (a u r s : ℝ) :
    Integrable (fun x => max (r + a*x) (s + u*x)) (gaussianReal 0 c.toNNReal) ∧
    normalBid c a u r s = r + normalCall (c * (a-u)^2) (r-s) ∧
    normalCall (c * (a-u)^2) (r-s) =
      ∫ x : ℝ, max ((u-a)*x - (r-s)) 0 ∂gaussianReal 0 c.toNNReal

  sharp {X : Safe m} {c} (hc : X.HasRate c) (a : Drop m) : b.screen.Sharp (a.wire X)
  displacement {X : Safe m} {c} (hc : X.HasRate c) (a u : Drop m) :
    let x := b.screen.cell (a.wire X)
    let y := b.screen.cell (u.wire X)
    let variance := c * (a.lim - u.lim)^2
    vol x = 0 ∧ call x y = normalCall variance ∧
      IntegrableOn (call x y) (Set.Ioi 0) ∧ dist x y ^ 2 = variance
  centered {X : Safe m} {c} (hc : X.HasRate c) (a : Drop m) :
    Balanced (hallO b.C (b.row X)) (b.screen.cell (a.wire X))
  tensor {X Y : Safe m} {c d} (hc : X.HasRate c) (hd : Y.HasRate d)
    (a : Drop m) :
    (X ◇ Y).HasRate (c+d) ∧
    b.screen.cell (a.wire X) ⊠ b.screen.cell (a.wire Y) = b.screen.cell (a.wire (X ◇ Y))
  empty (a : Drop m) :
    (unitR : Safe m).HasRate 0 ∧ b.screen.cell (a.wire unitR) = hallO ..

def ColdWireLaws : Prop :=
  OperatorBounds ∧ ∀ [OperatorBounds] {ι : Type} {m : ValuedScale ι}
    (b : ColdModel m) (v : Tensor.Flat.Profile), b.RealizesProfile v → Drift b v

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
