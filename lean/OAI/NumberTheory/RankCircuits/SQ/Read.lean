/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Act

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)


abbrev screen (s) := (k.port s).total

/-- Readout on a single node. Includes the tuning. -/
def pixel (s) (U : (z.X s).Sub) (i : k.Rix) : (k.node s i).Sub :=
  (k.tuned s i .canon).image (z.paint s (k.prime i) .canon U)

/-- Reading a cut on the full screen. -/
def read (s) (U : (z.X s).Sub) : (k.screen s).Sub :=
  Sub.pi (k.pixel s U)

def spin (s : Slot) (d : k.corr.samples) : k.screen s ⟶ₕ k.screen s :=
  Hom.block (k.turn s d)

/-- Price of a cut for the correction. -/
def cost (s) (U : (z.X s).Sub) : z.G.R :=
  penalty k.corr.c (fun d => (k.spin s d).image (k.read s U))

@[legal] theorem legal_screen : Legal k.screen := by unfold screen; legal
@[legal] theorem legal_pixel : Legal k.pixel := by unfold pixel; legal
@[legal] theorem legal_read : Legal k.read := by unfold read; legal
@[legal] theorem legal_spin : Legal k.spin := by unfold spin; legal
@[legal] theorem legal_cost : Legal k.cost := by unfold cost; legal

def eye (s : Slot) (M : Swatch) :
    (k.port s).Sensor (fun p => z.Y s p (M p)) :=
  fun i => k.tuned s i (M (k.prime i))

@[legal] theorem legal_eye : Legal k.eye := by unfold eye; legal

variable {s : Slot} {M : Swatch}

theorem peek_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.port s).peek (z.slot s x M) (k.eye s M) U = k.pixel s U := by
  funext i
  change (k.tuned s i (M (k.prime i))).image
    ((z.slot s x M).red (k.prime i) U) = _
  rw [z.slot_red hs (k.has i) x (hm.worn _ (k.has i)),hm.canon (k.distant i)]
  rfl

theorem read_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.port s).read (z.slot s x M) (k.eye s M) U = k.read s U :=
  congrArg Sub.pi (k.peek_slot hs x hm U)

theorem reading_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.label s x M).reading U = fun d => (k.spin s d).image (k.read s U) := by
  funext d
  rw [← k.read_slot hs x hm U]
  unfold spin Correction.Label.reading Correction.Port.read
  refine Eq.trans ?_ (Hom.image_block_pi).symm
  apply congrArg Sub.pi
  funext i
  exact Hom.image_comp ..

theorem cost_slot (hs : z.Live s) (x) (hm : k.Ready M) (U) :
    (k.label s x M).cost U = k.cost s U :=
  congrArg (penalty k.corr.c) (k.reading_slot hs x hm U)

/-- Affordability at the roof. -/
theorem slot_mod_iff (s x M U) :
    z.r.Mod ((k.slot s x M).d U) ↔ z.r.Mod ((z.slot s x M).d U) :=
  (k.label s x M).affordable U

/-- Correction formula at roof affordability. -/
theorem slot_degree (hs : z.Live s) {x} (hm : k.Ready M) {U}
    (h : z.r.Mod ((z.slot s x M).d U)) :
    (k.slot s x M).d U =ₐ[z.r.v] (z.slot s x M).d U - k.cost s U := by
  rw [← k.cost_slot hs x hm]
  exact (k.label s x M).degree h

theorem slot_volume (hs : z.Live s) (x) (hm : k.Ready M) :
    (k.slot s x M).vol =ₐ[z.r.v] (z.slot s x M).vol - k.cost s ⊤ := by
  rw [← k.cost_slot hs x hm]
  exact (k.label s x M).volume

end OAI.NumberTheory.RankCircuits.SQ.Setup
