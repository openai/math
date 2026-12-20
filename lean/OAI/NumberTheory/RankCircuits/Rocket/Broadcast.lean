module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Rocket.Screen
public import OAI.NumberTheory.RankCircuits.Rocket.Bounce

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Tunnel Harp Hearth Dynamo
set_option synthInstance.maxSize 4096
variable {z : Archive} [z.Ukulele]
variable [PlaceAPI] [Rails] [z.Printer] [z.Airtime]
variable {s : Slot} (l : Low s)

variable {p : Permit} {Y : z.Z.Pt}

private lemma clears (h : z.Node p Y) :
    (z.express l).envelope.D (z.forward Y) = 0 := by
  refine le_antisymm ?_ (Loss.nonneg ..)
  apply le_trans (h.principle (by trop)
    (fun x => (z.express l).envelope.D (z.forward x)) ?_ ?_)
  · exact (((z.express l).link_iff ..).mp (z.exposed_seed l).link).1.le
  · change Legal (fun x : Subtype (z.Node p) =>
      (z.express l).envelope.D (z.forward.map' x.val (Node.fits x.prop)))
    legal
  · exact fun _ _ _ _ g => (Charged.beam g z.radiator).innovation (z.broadcast_express l)

variable {d : Tag} {w : Weights} {X : Pin → z.Z.Pt}

/-- Sparse report in Pool. In particular `.gap` holds at exact activated cost (through g). -/
lemma Charged.report (h : z.Charged p d w X Y) :
    (z.poolHarp s).Report (d.score z.E) w (fun i => z.onto l (X i)) (z.onto l Y)
      (gS.res (z.harp.cost d Y).val) :=
  (h.beam z.radiator).broadcast (z.broadcast_express l)
    (fun i => (z.express l).link _ (clears l (h.input i)))
    ((z.express l).link _ (clears l h.output))

/-- Every activated node is exposed: its High image links to Pool,
and that Pool point also links to Low. -/
lemma Node.exposed (h : z.Node p Y) : z.Exposed l Y := by
  refine ⟨h.fits,(z.visible_iff l _).mpr ⟨clears l h, le_antisymm ?_ (Loss.nonneg ..)⟩⟩
  apply le_trans (h.principle (by trop)
    (fun x => (z.localTube l).symm.envelope.D (z.onto l x)) ?_ ?_)
  · exact ((z.visible_iff l _).mp (z.exposed_seed l).visible).2.le
  · change Legal (fun x : Subtype (z.Node p) =>
      (z.localTube l).symm.envelope.D (z.ontoFit l x.val (Node.fits x.prop)))
    legal
  · exact fun _ _ _ _ g => (Charged.report l g).innovation (z.broadcast_local l).symm

end OAI.NumberTheory.RankCircuits.Archive
