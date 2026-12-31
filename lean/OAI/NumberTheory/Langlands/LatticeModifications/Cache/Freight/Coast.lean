module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Froth

/-! Flight at stamped seeds and packets; annual authority reduced to Setup. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}



abbrev leaf (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (x.stage U).bill F m

abbrev permanent (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (leaf x U F m).stamp

abbrev Packet (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (leaf x U F m).test.Packet

structure Coast (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) : Prop where
  setup : (leaf x U F m).Setup
  pad : 0 ≤ (m.station U F).pad
  ne : F.Nonempty
  good : ∀ i, (x.lamp m i).Good


abbrev garden (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (x.stage U).hedge m F

structure Landing (s : Stamp (x.machine m)) (v : Grain (x.machine m).N)
    (p : Packet x U F m) : Prop where
  grow : (garden x U F m).Grown v
  white : F.White (v.width + p.val.tag.width)
  left : s.Fits (m.station U F) v.box
  right : s.Fits (m.station U F) p.val.box

namespace Coast
variable (b : Coast x U F m) {v w : Grain (x.machine m).N}
    {s : Stamp (x.machine m)} {p : Packet x U F m}
include b

theorem scale : (permanent x U F m).Scaled (m.station U F) 1 :=
  b.setup.stamp.1.scaled

theorem reset (u : (garden x U F m).Grown v)
    (w : F.White (v.width + p.val.tag.width)) :
    Landing (permanent x U F m) v p where
  grow := u
  white := w
  left :=
    have h := b.setup.parcel (⟨_,u⟩,0)
    b.setup.stamp.2 _ h.allowed h.usage.spare
  right :=
    have h : (leaf x U F m).edict.loom.OK _ := p.2
    b.setup.stamp.2 _ h.allowed h.usage.spare

theorem flight (scale : s.Scaled (m.station U F) 1) (u : Landing s v p) :
    Flight (m.station U F) s (v.sheet 0) p.val :=
  have h : (leaf x U F m).edict.loom.OK _ := p.2
  ⟨scale, ⟨(b.setup.parcel (⟨_,u.grow⟩,0)).free,h.toParcel.free,
    (b.setup.use (⟨_,u.grow⟩,0) p).1⟩,u.left,u.right,u.white⟩

theorem skims {R : Region (x.machine m)} {k}
    (w : Scrip (m.station U F) (x.lamp m) R (permanent x U F m) s k)
    (scale : s.Scaled (m.station U F) 1) (u : Landing s v p) :
    Skims (m.station U F) (x.lamp m) (v.width + p.val.tag.width) k v.box p.val.box :=
  w.flight b.pad b.ne b.good (b.flight b.scale (b.reset u.grow u.white)) (b.flight scale u)

end Coast

theorem Landing.ag {s} {v w} {p : Packet x U F m} (h : Landing s v p)
    (g : (garden x U F m).Grown w) (e : w.ag = v.ag) : Landing s w p where
  grow := g
  right := h.right
  white := (show w.width = v.width from congr_arg Aglet.width e) ▸ h.white
  left := by
    unfold Stamp.Fits
    rw [w.box_use, show w.w = v.w from congr_arg Aglet.w e, ← v.box_use]
    exact h.left
