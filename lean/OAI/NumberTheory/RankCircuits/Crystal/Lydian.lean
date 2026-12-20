/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Pier
public import OAI.NumberTheory.RankCircuits.Crystal.Ascent
public import OAI.NumberTheory.RankCircuits.Bard.Gate
public import OAI.NumberTheory.RankCircuits.Crystal.Shelter

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel Crystal.Deck Hearth Dynamo Harp Stencil Crystal.Port

open Tally in
private lemma sumlegs {f : Legs → topS.R} (h : Legal f) :
    Scale.sum f = f 0 + f 1 := by
  -- As in Harp.Duet
  rw [← Scale.sum_spike (I:=Legs) 0 (f 0),
      ← Scale.sum_spike (I:=Legs) 1 (f 1)]
  focus_sum; intro i
  have := legs_cases i
  have : (0:Legs) ≠ 1 := by standardize; decide
  grind

lemma flare_row (a c m i) : (flare a c m).Has (duetRow a i) (tick c i) := by
  rcases legs_cases i with rfl|rfl <;> simp [flare]

variable [z.Ukulele]

lemma pier_load (a c) :
    z.poolLoad (pier z.E a c) =
      z.poolLoad (register z.E (duetRow a 0) (tick c 0)) +
      z.poolLoad (register z.E (duetRow a 1) (tick c 1)) := by
  ext X
  rw [poolLoad_eq,poolLoad_eq,poolLoad_eq]
  simp only [Loss.smul_apply,Loss.add_apply]
  rw [Loss.rsum_apply (by legal),Loss.rsum_apply (by legal),Loss.rsum_apply (by legal)]
  rw [Scale.sum_prod (I:=Legs) (J:=Col) (G:=topS) (by legal),sumlegs (by legal)]
  simp only [pier_root,pier_rate,ifst_ipair,isnd_ipair,mul_add]

/-- Duo spectroscope. -/
structure Lydian (X : z.Z.Pt) (a : Duet) (c : Clocks) : Prop where
  clocks : ∀ i, |tick c i| ≤ clockCap
  bass : z.Bass (pier z.E a c) X

variable [z.PitchEngine] [z.Printer] [z.Weld]

variable {z} {X : z.Z.Pt} {a : Duet} {c : Clocks}

lemma Fired.lydian {p m} (h : z.Fired p (flare a c m) X) :
    z.Lydian X a c := by
  have stage i := Fired.stageRow h (flare_row _ _ _ i)
  have bass i := (stage i).bassRow
  have ready : (pier z.E a c).Ready gS :=
    ⟨(bass 0).ready.1,inferInstance,fun p => by rw [pier_rate]; exact (bass _).ready.fine _⟩
  have expose i : Loss.Exposed gS z.sounds
      (z.poolLoad (register z.E (duetRow a i) (tick c i))) (z.harp.cost (flare a c m)) := by
    rw [z.register_load _ (stage i).clock]
    exact ((z.paysRow h.ok (flare_row _ _ _ i)).exposed.up (by trop)).scale_left (by rtrop)
  refine ⟨fun i => (stage i).clock, ?_, ?_, ?_⟩
  · obtain ⟨w,Y,g⟩ := h
    rw [g.eq]
    apply (z.venue_gate g).resonates ready
    rw [z.pier_load]
    exact (expose 0).add (expose 1)
  · intro p; rw [pier_rate]; exact (bass _).tiny _
  · intro p; rw [pier_root]; exact (bass _).pass _

end OAI.NumberTheory.RankCircuits.Archive
