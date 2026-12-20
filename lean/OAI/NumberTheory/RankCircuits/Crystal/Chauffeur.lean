/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Enamel
public import OAI.NumberTheory.RankCircuits.Crystal.Mobile
public import OAI.NumberTheory.RankCircuits.Crystal.Tether
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA

open Square

lemma Lacquer.price {E : EC.Env} {I : Obj.{0}} [HFinite I] {A : (field E).mat I I}
    (h : Lacquer E A) : NF.price A ≤ sealCost :=
  Exists.elim h fun _ e => e.1.price

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) {A : ActorMat z.E}

lemma ready_varnish (h : Varnish z.E A) :
    z.main.ReadyPilot (z.main.vert (z.mainActor A)) := by
  have b := (h.1.clone z.mainActor_clone).price
  constructor
  · rw [z.main.priceB_vert, Params.price]
    trop [NF.price_nonneg (z.mainActor A)]
  · intro σ; rw [z.main.vert_apply]; exact z.mainActor_clone.full h.2.1


section

/-- Actor vertical pilot action at the main cold station. Raw. -/
abbrev stagePilot (s : Slot) (A : ActorMat z.E) : (z.main.X s).Aut :=
  z.main.pilot s (z.main.vert (z.mainActor A))

/-- Actor vertical action at the main cold station, through g. -/
abbrev stageOp (s : Slot) (A : ActorMat z.E) : (z.stageView s).Aut :=
  (z.stageView s).act (z.stagePilot s A)

@[legal] theorem legal_stagePilot : Legal z.stagePilot := by unfold stagePilot; legal
@[legal] theorem legal_stageOp : Legal z.stageOp := by unfold stageOp; legal

lemma stagePilot_hom {s} (hs : z.main.Live s) (h : Varnish z.E A) :
    (z.stagePilot s A).hom = z.main.ver s (z.mainActor A) :=
  z.main.pilot_hom hs (z.ready_varnish h)

end
variable [PlaceAPI]

lemma tether_stagePilot {s p} (hs : z.main.Live s) (hp : z.main.Has p)
    (hr : ¬ z.k.Ram p) (hb : Harbor z.E p) (h : Varnish z.E A) :
    z.main.Tether s p (z.stagePilot s A) (Cab.vert (z.mainActor A)) := by
  refine z.main.tether_vert hs hp hr (z.ready_varnish h) ?_
  exact z.mainActor_clone.unitAt (h.2.2 p hb)

end OAI.NumberTheory.RankCircuits.Archive
