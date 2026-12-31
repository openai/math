module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Curl
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult

/-!
# Whiskering skates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Stereo Tide

/-- Extra hardiness condition for joint low currents. -/
structure Stamina (f : Starlight) (U : UFrame I) (m : f.records I) (t : Twin) : Prop where
  wr {u v a c b} {g : Tape (f.press m) a c}
    (x : Swarm (m.station U t.fx) u a) (z : Swarm (m.station U t.fx) u c)
    (y : Swarm (m.station U t.fy) v b) :
    Hardy (m.station U t.fx) (f.lamp m) g →
      Hardy (m.station U t.face) (f.lamp m) (g.wr b)
  wl {u v a b c} {g : Tape (f.press m) b c}
    (x : Swarm (m.station U t.fx) u a)
    (y : Swarm (m.station U t.fy) v b) (z : Swarm (m.station U t.fy) v c) :
    Hardy (m.station U t.fy) (f.lamp m) g →
      Hardy (m.station U t.face) (f.lamp m) (g.wl a)

namespace Slate

variable {p : (f.years I).Buttons} {d : ℕ → ℕ} {t : Twin}
  (re : Ready U p d t m)
  {firm : Prop} {u v : Qty} {a b c h : Slate f U m}

include re in
lemma splits (x : a.Floats t.fx u) (y : b.Floats t.fy v) :
    a.Splits b :=
  re.soloSlot.mult re.sep (re.staysL x) (re.staysR y)

variable [Serre.Available.{0}]

abbrev pair (a b : Slate f U m) := f.see U (a.full ⊗ₒ b.full)

/-- Path with joint reading. -/
def Skip (t : Twin) (firm : Prop) (u : Qty) (a b c h : Slate f U m)
    (α : IsoA (a.pair b) (c.pair h)) :=
  ∃ i, Current (m.station U t.face) (f.lamp m) firm
      (Tandem (m.station U t.face) (f.lamp m) {t.x} {t.y} u)
      (a.box.mul b.box) (c.box.mul h.box) i ∧
    α.hom ≫ₐ c.fuse h = a.fuse b ≫ₐ i.hom

namespace Skip

variable {α : IsoA (a.pair b) (c.pair h)}

lemma symm (k : Skip t firm u a b c h α) : Skip t firm u c h a b α.symm := by
  obtain ⟨i,w,e⟩ := k
  refine ⟨_, w.symm, ?_⟩
  simpa using (congrArg (fun z => α.inv ≫ₐ z ≫ₐ i.inv) e).symm

lemma trans {j k : Slate f U m} {β : IsoA (c.pair h) (j.pair k)}
    (x : Skip t firm u a b c h α) (y : Skip t firm u c h j k β) :
    Skip t firm u a b j k (α.trans β) := by
  obtain ⟨i,w,e⟩ := x
  obtain ⟨i',w',e'⟩ := y
  refine ⟨_,w.trans w',?_⟩
  rw [IsoA.trans_hom,Mor.seq_assoc,e', ← Mor.seq_assoc,e]
  exact Mor.seq_assoc ..

include re

lemma edge (x : a.Floats t.fx u) (y : b.Floats t.fy v)
    (z : c.Floats t.fx u) (k : h.Floats t.fy v)
    (g : Tape (f.press m) (a.box.mul b.box) (c.box.mul h.box))
    (hard : firm → Hardy (m.station U t.face) (f.lamp m) g)
    (sq : α.hom ≫ₐ c.fuse h = a.fuse b ≫ₐ mealMap U (f.lamp m) g) :
    Skip t firm (u+v) a b c h α := by
  have m : (mealMap U (f.lamp m) g).IsIso := by
    have s := (splits re x y).fuse
    have e := (splits re z k).fuse
    have h : s.iso.inv ≫ₐ α.hom ≫ₐ c.fuse h = mealMap U (f.lamp m) g := by
      rw [sq, ← Mor.seq_assoc]
      change (s.iso.inv ≫ₐ s.iso.hom) ≫ₐ _ = _
      simp
    rw [← h]
    exact s.iso.inv_isIso.seq (α.hom_isIso.seq e)
  exact ⟨m.iso, .edge (re.mulSwarm x y) (re.mulSwarm z k) ⟨g,rfl,hard⟩, sq⟩

variable (e : Echo U f.W) (st : firm → Stamina f U m t)
include st

lemma wr {α : a.Change c} (j : Skates t.fx firm u a c α) (y : b.Floats t.fy v) :
    Skip t firm (u+v) a b c b (e.A.wrIso α b.full) := by
  refine Skates.byEdges re.l
    (fun a c _ _ α => Skip t firm (u+v) a b c b (e.A.wrIso α b.full)) ?_ ?_ ?_ j
  · intro a c x z α g l k
    apply edge re x y z y (g.wr b.box) (fun h => (st h).wr x z y (k h))
    rw [Active.wrIso_hom, ← l]
    exact fuse_wr e g (splits re x y).poses (splits re z y).poses
  · intro _ _ _ _ _ i
    exact i.symm
  · intro _ _ _ _ _ _ α β i j
    convert i.trans j using 1
    exact IsoA.ext (e.A.wr_seq α.hom β.hom _)

lemma wl {β : b.Change h} (j : Skates t.fy firm v b h β) (x : a.Floats t.fx u) :
    Skip t firm (u+v) a b a h (e.A.wlIso a.full β) := by
  refine Skates.byEdges re.r
    (fun b h _ _ β => Skip t firm (u+v) a b a h (e.A.wlIso a.full β)) ?_ ?_ ?_ j
  · intro b h y z β g l k
    apply edge re x y x z (g.wl a.box) (fun h => (st h).wl x y z (k h))
    rw [Active.wlIso_hom, ← l]
    exact fuse_wl e g (splits re x y).poses (splits re x z).poses
  · intro _ _ _ _ _ i
    exact i.symm
  · intro _ _ _ _ _ _ α β i j
    convert i.trans j using 1
    exact IsoA.ext (e.A.wl_seq _ α.hom β.hom)

lemma both {α : a.Change c} {β : b.Change h}
    (i : Skates t.fx firm u a c α) (j : Skates t.fy firm v b h β) :
    Skip t firm (u+v) a b c h ((e.A.wrIso α b.full).trans (e.A.wlIso c.full β)) :=
  (wr re e st i j.start).trans (wl re e st j i.stop)

end Skip
end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
