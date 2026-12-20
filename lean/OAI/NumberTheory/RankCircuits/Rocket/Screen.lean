module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Rocket.Glass
public import OAI.NumberTheory.RankCircuits.Rocket.Beam
public import OAI.NumberTheory.RankCircuits.Lantern.Rays

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Tunnel Harp Hearth Dynamo
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable [PlaceAPI] [Rails] [z.Printer] {s : Slot}

/-- Availability for broadcast: combines Sparse tightness
and visibility of the basic enacted points. -/
class Airtime : Prop extends z.PrinterOK where
  emission : z.Radiator
  screen {s : Slot} (l : Low s) (x : z.Cast) :
    z.Visible l (z.Zdrop (z.enact x))

variable [z.Airtime]

lemma radiator : z.Radiator := Airtime.emission

variable (l : Low s)

lemma exposed_enact (x : z.Cast) :
    z.Exposed l (z.enact x) :=
  ⟨⟨_,by rtrop,z.box_enact_one _⟩, Airtime.screen l x⟩

lemma exposed_seed : z.Exposed l z.seed := z.exposed_enact l _
lemma exposed_mt : z.Exposed l z.mt := z.exposed_enact l _
lemma exposed_shadowMT (hide) : z.Exposed l (z.shadowMT hide) :=
  z.exposed_enact l _

variable {B : NSA.Obj.{0}}

lemma exposed_ray (X : Packet z.E ⟶ᵢ B) : z.Exposed l (z.ray X) :=
  z.exposed_enact l _

lemma exposed_back (X : Packet z.E ⟶ᵢ B) : z.Exposed l (z.back X) :=
  z.exposed_enact l _

end OAI.NumberTheory.RankCircuits.Archive
