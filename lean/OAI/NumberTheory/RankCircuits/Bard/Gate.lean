module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass
public import OAI.NumberTheory.RankCircuits.Lantern.Still
public import OAI.NumberTheory.RankCircuits.Harp.Recital

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open Arena Dynamo Harp Hearth ScaleSeq
variable (z : Archive) [z.Ukulele] [z.Printer]

variable {p : Permit} {d : Tag} {X : Pin → z.Z.Pt} {Y : z.Z.Pt} {w : Weights}

open Ramp

section
variable [z.Weld]

theorem venue_nodes_base (h : ∀ i, z.Node p (X i)) : z.Venue registerScale X :=
  ⟨⟨by rtrop, by rw [mass_Z]; rtrop,
    ⟨visor+visor,by rtrop,by rtrop,fun i => (h i).visored⟩,z.sounds_comm⟩,
    fun i => (h i).gentle⟩

theorem venue_gate_base (h : z.Charged p d w X Y) : z.Venue registerScale X :=
  z.venue_nodes_base h.input

theorem venue_seed_base : z.Venue registerScale (fun _ => z.seed) :=
  ⟨⟨by rtrop, by rw [mass_Z]; rtrop,
    ⟨visor+visor,by rtrop,by rtrop,fun _ => z.box_seed⟩,z.sounds_comm⟩,
    fun _ => z.gentle_seed⟩

theorem venue_nodes (h : ∀ i, z.Node p (X i)) : z.Venue gS X :=
  (z.venue_nodes_base h).up zone_gS

theorem venue_gate (h : z.Charged p d w X Y) : z.Venue gS X :=
  z.venue_nodes h.input

theorem venue_seed : z.Venue gS (fun _ => z.seed) :=
  z.venue_seed_base.up zone_gS

variable {z}

theorem Fired.stageRow [z.PitchEngine] (h : z.Fired p d Y) {r t} (u : d.Has r t) :
    z.StageRow r t Y := by
  obtain ⟨w,X,g⟩ := h
  rw [g.eq]
  exact (z.paysRow g.ok u).stage (z.venue_gate_base g) w

end

theorem seed_rail : z.seed.box rail := z.box_seed.mono (by rtrop)

variable {z}

theorem Node.railed (h : z.Node p Y) : Y.box rail := h.visored.mono (by rtrop)

theorem Fired.pen (h : z.Fired p d Y) {r t} (u : d.Has r t) :
    z.penLoss r Y = 0 := by
  obtain ⟨w,X,g⟩ := h
  rw [g.eq]
  exact (z.paysRow g.ok u).pen w (fun i => Node.railed (g.input i))

theorem Fired.penalty_zero {f : Fuel} {c} (h : z.Fired p (.burn f c) Y) :
    z.harp.penalty f Y = 0 :=
  z.penalty_zero (fun _ _ u => h.pen ((Tag.has_burn ..).mpr u))

end Archive
end OAI.NumberTheory.RankCircuits
