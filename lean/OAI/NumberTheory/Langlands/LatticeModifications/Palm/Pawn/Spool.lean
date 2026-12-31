module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Bolt
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Samples
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
import OAI.NumberTheory.Langlands.TrussProducer

/-!
# Splitting the roll flat → rows

The ports are literal rows, so we can use `Ports.bind_rel` directly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

namespace Spine.Pilot

variable [Serre.Available.{0}]
variable {P} {h : P.Fits b n} {t : Spine P} (H : t.Pilot h)
include H

theorem spool : Nonempty t.Spool := by
  let rail : Ports.BindTruss P.J (fun _ => U) P.lamp.ink :=
    Heart.truss _ (W := P.V) ⟨id, tendsto_id⟩
  refine ⟨⟨rail.E, rail.scales, fun c d k => Ports.bind_clasp rail (H.vGood k d), ?_⟩⟩
  intro c c' d d' f g
  refine Ports.bind_rel rail (H.vGood g.src d) (H.vGood g.dst d') (f := P.lamp.map f)
    ⟨H.vPush g false, H.vPush g true⟩ ?_
  filter_upwards [g.pays, H.row_rules g.src d, H.row_rules g.dst d'] with j hp a b
  exact ⟨a.good, b.good, a.port_sends b hp⟩

theorem flight : t.Flies h :=
  H.flies H.spool.some H.tack

end Spine.Pilot

theorem flightLaw [Service] [DepositLaw] [SwitchgearAPI] : FlightLaw where
  fly h _ tied := (tied.pilot h).flight

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
