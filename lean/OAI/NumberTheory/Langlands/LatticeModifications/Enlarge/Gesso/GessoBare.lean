module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Gesso
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkedValue

/-! # Bare readings are annual studios -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG Filter
open scoped Ac

namespace Gesso

open PIT

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

/-- Ignore the reader: take bare readings from a viewer. Passing to
`.studio` is definitionally the original studio when `B.reader` is
`v.reader B.edict.st.U`. -/
@[implicit_reducible]
def bare (B : Playbill M D ι) (v : Viewer M) : Gesso I ι where
  U := B.edict.st.U
  H i := (v.lamp i).H
  test := B.test
  seed := B.seeds
  live := B.roll.live
  obj x p := v.obj (B.plate x p.val).box
  map x {p q} f := v.map (B.packetMX x p q (B.edict.program.rep f))
  stroke e p := v.map (B.edgeMX e p)

/-- Readings on a live packet do not use the out-of-range default:
the stamped word qualifies for the bare swarm bound. -/
theorem bare_bounded [CastLaw] [Bare.Hand]
    {B : Playbill M D ι} {b : ℕ} {v : Viewer M}
    (h : B.Stocked b) (d : Bare.Dock B.edict.st v.lamp) :
    (bare B v).Bounded := by
  intro x p l
  have h' : B.roll.live x p := l
  have a := (h.lit h').toValue d.aboard.pad h.basic.heading
  exact Bare.Hand.bounded d a.swarm

end Gesso

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
