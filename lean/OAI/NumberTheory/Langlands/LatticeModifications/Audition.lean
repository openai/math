module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! # Qualifying seeds for the print -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT

namespace PIT.Playbill

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {x y : B.seeds.Obj}

-- Control projection reductions across PIT wrappers
set_option backward.isDefEq.lazyProjDelta false

theorem Setup.onStage (s : B.Setup) (x : B.seeds.Obj) :
    (B.context x).Global B.edict :=
  ⟨s.context _,fun _ q => s.use x ⟨_,q⟩⟩

theorem Setup.markedPacket (s : B.Setup) (x : B.seeds.Obj) (p : B.edict.Packet) :
    Marked B.edict.st B.stamp.mark (B.plate x p.val) :=
  let q : B.edict.loom.OK _ := p.ok
  (s.context x).marked_mul q.toParcel (s.use _ p)

theorem Stocked.print [Upper.Theorem] {b} (s : B.Stocked b) (x : B.seeds.Obj) :
    B.test.Print (B.roll.live x) (B.roll.obj x) (B.roll.map x) :=
  let g := s.toSetup.onStage x
  let p := s.verified.global g
  ⟨⟨fun {a} => p.id a, fun {_ _ _} => p.comp, fun {_ _} => p.add⟩,
    Upper.Theorem.verified s.basic s.rise s.verified g⟩


namespace Stocked

variable {b} (s : B.Stocked b) (e : B.seeds.edge x y)
include s

private theorem good : B.edict.guard.Good B.edict.st.U :=
  s.basic.guard.mono fun _ h => h.1

private theorem legal : B.grove.hedge.Legal (B.grove.shoot _ e) := by
  have h : B.grove.hedge.Coherent := by
    unfold Hedge.Coherent; rw [s.guard,s.station]; exact good s
  cases e with
  | horizontal a _ => exact a.legal
  | vertical _ _ => exact Hedge.legal_id h _

theorem edgePass {a : Passage M D} (h : a.Admits B.edict) (p : B.edict.Packet)
    (hx : B.roll.live x p) (hy : B.roll.live y p) :
    a.pass false (B.plate x p.val) (B.plate y p.val) (B.edgeMX e p) := by
  have j := legal s e
  refine h.growth _ _ _ ⟨⟨_,s.toSetup.markedPacket _ _⟩,hx⟩
    ⟨⟨_,s.toSetup.markedPacket _ _⟩,hy⟩ ?_ ?_ ?_
  · rw [← s.station]
    exact j.width.mono fun i h => add_le_add_left (add_le_add_right h _) _
  · rw [plate_yaw,plate_yaw,Heading.relax, add_sub_add_right_eq_sub]
    cases e with
    | horizontal _ d =>
      change B.edict.head.eff (d - d)
      rw [sub_self]; exact s.basic.heading.zero
    | vertical _ e => exact e.down

  · have w : B.edict.guard.OK B.edict.st.U (B.grove.mx _ e) := by
      rw [← s.guard,← s.station]
      exact j.accepts.mono fun _ hi _ _ _ => hi
    exact (w.wl (good s) _).wr (good s) _

theorem edgeSquare {p q : B.edict.Packet} {f}
    (h : B.edict.program.Go false p.val q.val f) :
    ((B.edgeMX e p).seq (B.packetMX y p q f)).Same B.edict.st.U
      ((B.packetMX x p q f).seq (B.edgeMX e q)) := by
  have w : (B.grove.mx _ e).Uses B.edict.st.U B.grove.hedge.region := by
    rw [← s.station]
    exact (legal s e).supports.mono fun _ hi _ _ _ => hi
  exact (w.wl B.stamp.batch).interchange (Loom.uses h) s.regions

theorem performs [Upper.Theorem] : B.Cast where
  marked := s.toSetup.markedPacket
  print := s.print
  map x _ _ _ g hx hy := (s.verified.global (s.toSetup.onStage x)).arrow hx hy g
  pass h _ _ e := s.edgePass e h
  swap e _ _ _ := s.edgeSquare e

end Stocked
end PIT.Playbill

theorem audition [Upper.Theorem] : CastLaw where
  cast s := s.performs

end OAI.NumberTheory.Langlands.LatticeModifications
