module

public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Gauge.DiracRepresentation
public import OAI.Yamabe.Dirac.CliffordIndexDef
public import OAI.Yamabe.Monopole.BackgroundDefs
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Gauge.FredholmAugmentation
import OAI.Yamabe.Dirac.CliffordIndex

namespace OAI

/-! The index of the gauge equations equals the full Dirac symbol index.
No sphericality required here.
-/

public section

namespace Yamabe.Index

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
open Manifolds Monopole Fredholm Gauge

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem pair_index_bridge [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    (Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0).index =
      fullSymbol.index B q.solderForm := by
  have hB : B.Regular ⊤ := Fact.out
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun x => hq.solder x (Set.mem_univ x)
  have hadj : B.adjointGaugeBundle.Regular ⊤ := hB.push SpinGaugeGroup.adj
  obtain ⟨A, hA⟩ := hadj.exists_conn
  have hop := fullSymbol.sym.firstOrder hB hθ (joinedConnection_cSm hB hθ hA)
  calc
    _ = (principalPair B q.solderForm A m).index :=
      ((near_principalPair (B := B) (m := m) hA hq 0).symm.index_eq (principalPair_good hθ hA)).symm
    _ = (fullDirac B q.solderForm A m).index := index_principalPair hθ hA
    _ = fullSymbol.index B q.solderForm :=
      ((fullSymbol.ellSym hB hθ).symbolIndex_eq_index hop m).symm

omit [MeasurableSpace X] [BorelSpace X] in
theorem index_bridge (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) :
    monopoleIndex q B = fullSymbol.index B q.solderForm := by
  let hb : Fact (B.Regular ⊤) := ⟨hB⟩
  rw [monopoleIndex, dite_eq_left hb]
  exact pair_index_bridge hq gaugeOrder

end Yamabe.Index

end

end OAI
