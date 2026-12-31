module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClientCam
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Lines
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frill
import OAI.NumberTheory.Langlands.LatticeModifications.Ballet.Rehearsal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

import OAI.NumberTheory.Langlands.AcReassociation
/-! # The client's script -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Client

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  (c : F.Client L m A)

def pas : Scene.Pas (A := F.scene L) (t := c.t) (F := c.R) c.q.gauge.look c.cam
    c.v.op.carriage c.render.via.toAF where
  live := F.roll.live
  W := c.q.wire
  row := c.q.row
  step x a n l _ := c.q.step x a n l

def script : c.pas.Script where
  edge := c.q.say
  test := c.q.sound

private abbrev lace : Frill M c.cam.test where
  stamp := F.stamp.batch
  pkt p := p.val.box
  arrow u i := (F.edict.program.rep u).val i (c.l.mask i)

private lemma lace_ready (s : F.bill.Setup) :
    c.lace.Ready F.hedge F.eff F.roll.live where
  bank := c.v.op.bank
  sat _ _ _ := .rfl
  bound := c.l.bound
  arrow u := by
    have h := Loom.uses (L := F.edict.loom) (F.edict.program.go_rep u)
    have k : (F.edict.program.rep u).Uses F.hedge.st.U (fun i => (F.hedge.region i)ᶜ) := by
      have eq : F.hedge.st = F.edict.st := s.station
      rw [eq]
      exact h.mono (s.regions.mono fun _ d => d.le_compl_left)
    exact Filter.Eventually.mono k fun i g => g (c.l.mask i)

lemma choreography [Rollout.Tools] (s : F.bill.Setup) :
    c.pas.Choreography (z := c.z) c.vault F.base c.script :=
  Ballet.choreography (i := c.q.gauge.look) (A := F.scene L) (t := c.t)
    (c := c.cam) (z := c.z) c.render (Frill.ballet c.v.op.clear (c.lace_ready s)) c.q.row
    (Frill.sound c.v.op.clear (c.lace_ready s)) c.v.good.clear

set_option backward.isDefEq.respectTransparency.types false in
lemma split (x p l) : (c.q.row x p l).SplitMono := by
  obtain ⟨g,e⟩ := c.v.liner.split x p l
  exact ⟨(c.tie _).inv ≫ₐ g ≫ₐ (c.ready.snap _ _ _).inv, by
    rw [Prompt.row,Mor.seq_assoc,Mor.seq_assoc]
    erw [raₐ% IsoA.hom_inv,raₐ% e, IsoA.hom_inv]⟩
lemma tracks [RoofLaw] {b} (v : F.studio.Correct b) :
    c.pas.Tracks (z := c.z) c.vault c.script where
  clear := c.clear v.rich.resolves
  high := v.tail
  good := c.ok
  test := c.v.beam
  edge := c.v.line
  header x p l := by
    rcases c.v.header with h|h
    · obtain ⟨g,e⟩ := c.split x p l
      exact ⟨g,e,h _⟩
    · have k : (c.q.row x p l).IsIso :=
        (c.ready.snap x p l).hom_isIso.seq ((h _ _ _).seq (c.tie _).hom_isIso)
      change (c.pas.row _ _ _).IsIso at k
      obtain ⟨g,e,f⟩ := k
      refine ⟨g,e,?_⟩
      rw [f, ← c.R.map_aid]
      exact (c.vault.bank _).map _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Client
