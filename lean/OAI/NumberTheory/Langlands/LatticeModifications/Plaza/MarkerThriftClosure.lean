module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.MarkerThriftAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.MarkerThriftProof
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.StampClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalDay
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.CryosClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

/-!
# Awarding the marker eventually in Days
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Solo Wall Supply AG
open scoped AG.Concrete LatticeModifications.Concrete

set_option autoImplicit false

theorem markerThrift [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W] {I : Type} {U : UFrame I} (H : Station t.W U)
      [MarkActionLaws H.R.p H.R.k H.R.n H.R.E], H.MarkerThrift t.d t.r t.c := by
  filter_upwards [prize, TraceCharge.stamping, haveNativity, localMarket,
    TraceCharge.cirrus] with t prize stam nat market cirrus payroll I U H mark
  have st : H.MarkerStanding t.c := by
    intro G n B ready s
    exact ⟨stam.denom s, cirrus.rime s⟩
  exact st.markerThrift prize market nat.2

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
