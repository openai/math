module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Merge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# Swell eligibility

Plate and merge lemmas.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Cuisine Cache.Freight

variable {I : Type} {M : Machine I}

namespace PIT.Station.Fork.Sync

variable {X Y Z : Station I} {h : X.Fork Y Z} {mx my m} (s : h.Sync mx my m)
  {x p u c y q v e}
include s

lemma swell
    (a : Swell M X x p u mx c) (b : Swell M Y y q v my e) :
    Swell M Z (x+y) (p.mul q) (u+v) m (c*e) :=
  ⟨s.marked_pair a.marked b.marked (), h.graft.white_add a.white b.white,
    s.hasMass a.mass b.mass⟩

lemma joint_swell (d : Bool)
    (a : Swell M X x p u mx c) (b : Swell M Y y q v my e) :
    Swell M Z (x+y) (Cache.Freight.joint d p q) (u+v) m (c*e) := by
  cases d
  · exact s.swell a b
  · rw [add_comm x, add_comm u, mul_comm]
    exact s.symm.swell b a

end PIT.Station.Fork.Sync

namespace Supply.Face.Graft

variable {S : Theme I} {X Y Z : Face} (g : X.Graft Y Z) (m : S.Records) (U : UFrame I)

include g

lemma fork : (m.station U X).Fork (m.station U Y) (m.station U Z) :=
  ⟨g, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma sync : (g.fork m U).Sync (m.mark X) (m.mark Y) (m.mark Z) :=
  (g.fork m U).lane_sync m.roster.lane

end Supply.Face.Graft

namespace PIT.Stamp.Final

variable {t : Stamp M} {s : Station I} {D : Type} {r r' : Roles I} {p q : Sheet M.N D}

lemma to_context (h : t.Final s) (a : Parcel M s r p) :
    Context.OK s ⟨t, p⟩ :=
  ⟨h.1, a.free, h.2 _ a.allowed a.usage.spare⟩

lemma to_use (h : t.Final s) (a : Parcel M s r p) (b : Parcel M s r' q)
    (roles : ∀ᶠ i in s.U.f, Disjoint (r i) (r' i)) :
    Context.Use s ⟨t, p⟩ q.box.use := by
  refine ⟨?_, h.2 _ b.allowed b.usage.spare⟩
  filter_upwards [roles, a.usage.roles, b.usage.roles] with i d u v
  exact Finset.disjoint_left.mpr fun t a b => Set.disjoint_left.mp d (u t a) (v t b)

variable [AddCommGroup D]

lemma one_swell (h : t.Final s) (a : Parcel M s r p) (w : s.F.White p.tag.width) :
    Swell M s p.tag.width (t.batch.mul p.box) p.tag.year t.mark (rank M s.U p.box) := by
  have cp := h.to_context a
  have u := cp.marked.resetYaw ()
  rw [Context.tag] at u
  exact ⟨u, w, cp.hasMass⟩

lemma stack_swell (h : t.Final s) (a : Parcel M s r p) (b : Parcel M s r' q)
    (roles : ∀ᶠ i in s.U.f, Disjoint (r i) (r' i))
    (w : s.F.White (p.tag.width + q.tag.width)) :
    Swell M s (p.tag.width + q.tag.width) (stack t.batch p.box q.box)
      (p.tag.year + q.tag.year) t.mark (rank M s.U p.box * rank M s.U q.box) := by
  have cp := h.to_context a
  have u := (cp.marked_mul b (h.to_use a b roles)).resetYaw ()
  rw [Sheet.mul_tag, Context.tag] at u
  exact ⟨u, w, cp.hasMass.mul b⟩

end PIT.Stamp.Final

end OAI.NumberTheory.Langlands.LatticeModifications
