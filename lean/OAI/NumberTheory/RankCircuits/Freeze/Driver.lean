module

public import OAI.NumberTheory.RankCircuits.Freeze.Launch
public import OAI.NumberTheory.RankCircuits.Freeze.SetOff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

variable [SQ.Passage]

/-- Delivery on an archive with a suitable bay; see Voyage. -/
theorem deliver [Producer] {a : Bay}
    (ld : z.Pursuit)
    (anchor : z.harp.Anchor z.seed a)
    (energy : Chart z a)
    (geometry : ∀ {R : Cruise z}, R.Valid a → R.Geometry)
    (wheel : Turntable z)
    (screen : z.Gobo (Archive.actorTag z.E) z.seed) :
    Nonempty (Flare z) := by
  obtain ⟨R,_,valid,prize⟩ := jackpot anchor ld low0_low
  have p : R.Presto := ⟨⟨_,valid,energy⟩,geometry valid⟩
  obtain ⟨Y,h⟩ := (p.manifest wheel (R.supply screen)).arrives p (prize.placid anchor valid p.geo)
  exact ⟨h.ignite⟩

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
