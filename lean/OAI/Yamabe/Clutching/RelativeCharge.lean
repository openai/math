module

public import OAI.Yamabe.Clutching.MarkedFilling
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.MeasuredManifold

namespace OAI

/-!
# Relative charge
-/

public section

noncomputable section
namespace Yamabe.Clutching.MarkedFillings

open Yamabe.Manifolds Yamabe.Monopole

venues E EE
venues Y EY

open Set

/-- Gauge connection on seam in restricted tube frame. -/
@[expose] def seamConn (t : Tube E Y) (s : FramedBundle E Y SpinGaugeGroup)
    (A : Connection E AdjointGaugeGroup) : Connection Y AdjointGaugeGroup :=
  (s.bundle.adjointGaugeBundle.pull t.centralSlice).potential (fun y => SpinGaugeGroup.adj (s.frame (0, y))) (Connection.pull t.centralSlice A)

/-- Chern-Weil charge with Chern-Simons boundary correction in tube frame.
Independent of connection; see `MarkedFillings.relativeCharge_formula`. The sign uses Stokes
with positive tube time first (outward normal first for `Side.neg`). -/
def relativeCharge (t : Tube E Y) (o : Orientation E) (p : Orientation Y)
    (s : FramedBundle E Y SpinGaugeGroup) (i : Node) : ℝ :=
  let A := s.bundle.adjointGaugeBundle.defaultConn
  (o.integralForm univ (chernWeil s.bundle.adjointGaugeBundle A i) -
    t.side.boundarySign * p.integralForm univ (chernSimons 1 0 (seamConn t s A) i)) / (-8 * Real.pi ^ 2)

omit [FiniteDimensional ℝ EE] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
    [BorelSpace E] [Unparameterized E] [RegularModel E ⊤] [FiniteDimensional ℝ EY] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
theorem relativeCharge_def (t : Tube E Y) (o : Orientation E) (p : Orientation Y)
    (s : FramedBundle E Y SpinGaugeGroup) (i : Node) :
    let A := s.bundle.adjointGaugeBundle.defaultConn
    relativeCharge t o p s i =
      (o.integralForm univ (chernWeil s.bundle.adjointGaugeBundle A i) -
        t.side.boundarySign * p.integralForm univ (chernSimons 1 0 (seamConn t s A) i)) /
        (-8 * Real.pi ^ 2) :=
  by rfl

end Yamabe.Clutching.MarkedFillings

end

end

end OAI
