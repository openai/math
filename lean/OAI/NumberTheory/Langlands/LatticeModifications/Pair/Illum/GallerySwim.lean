module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Skip
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate.Copies

/-!
# Primitive Motion over twins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Stereo

lemma iso_switch {C : Ac} [Abel C] {X Y X' Y' : C}
    {a : Mor X Y} {b : Mor X' Y'} {u : Mor X X'} {v : Mor Y Y'}
    (hu : u.IsIso) (hv : v.IsIso)
    (sq : u ≫ₐ b = a ≫ₐ v)
    {k} {l} (h : v.push k = l) :
    u.push (a.pull k) = b.pull l := by
  rw [← hu.epic.push_pull (b.pull l), ← Mor.seq_pull, sq,
    Mor.seq_pull, ← h, hv.monic.pull_push]

variable [Serre.Available.{0}] {Z : Type}

structure Tidepool (t : Twin) (r : Recipe U (f.lamp m) Z) (wide : Qty → Prop)
    (firm : Prop) : Prop where
  swim : Switch (m.station U t.face) r wide firm
    (Tandem (m.station U t.face) (f.lamp m) {t.x} {t.y})
  stamina : firm → Stamina f U m t

namespace Slate

abbrev pairInk (a b : Slate f U m) (r : Recipe U (f.lamp m) Z) (w : Qty) (z : Z) :
    Sb (a.pair b) :=
  (a.fuse b).pull (r.k w _ z)

abbrev Pulses (a b : Slate f U m) (F : Face) (w : Qty) :=
  ∃ y mk c, Swell (f.press m) (m.station U F) w (a.box.mul b.box) y mk c

variable {p : (f.years I).Buttons} {d : ℕ → ℕ} {t : Twin} {r : Recipe U (f.lamp m) Z}
  {wide : Qty → Prop} {firm : Prop}
  (e : Echo U f.W) (re : Ready U p d t m)
  {a b : Slate f U m} {u v : Qty}

include re in
lemma skateSwivel (pool : Tidepool t r wide firm) (w : wide (u+v))
    {c h : Slate f U m} {α : a.Change c} {β : b.Change h}
    (i : Skates t.fx firm u a c α)
    (j : Skates t.fy firm v b h β)
    (l : a.Pulses b t.face (u+v)) (k : c.Pulses h t.face (u+v)) (z : Z) :
    Swivel e.d α β (a.pairInk b r (u+v) z) (c.pairInk h r (u+v) z) where
  test m n _ := by
    obtain ⟨_,_,_,x⟩ := l
    obtain ⟨_,_,_,y⟩ := k
    obtain ⟨s,path,sq⟩ := Skip.both re e pool.stamina
      (i.rotate re.l e m) (j.rotate re.r e n)
    have out := iso_switch (v:=s.hom) (IsoA.hom_isIso _) s.hom_isIso sq (pool.swim w x y path z)
    exact out

variable {t' : Twin} {n : f.records I} {s : Recipe U (f.lamp n) Z}

include re in
lemma upSwivel (re' : Ready U p d t' n)
    (rise : Rise U t.face m t'.face n)
    (cross : RiseCross (f.years I) t.face m n wide r s)
    (pool : Tidepool t' s wide firm) (w : wide (u+v))
    {c h : Slate f U n} {α : a.Change c} {β : b.Change h}
    (x : a.Floats t.fx u) (y : b.Floats t.fy v)
    (i : UpTo t'.fx firm u a c α)
    (j : UpTo t'.fy firm v b h β)
    (l : a.Pulses b t.face (u+v)) (k : c.Pulses h t'.face (u+v)) (z : Z) :
    Swivel e.d α β (a.pairInk b r (u+v) z) (c.pairInk h s (u+v) z) := by
  have carry := rise.carries re.xy re'.xy
  let A : a.Copies n := ⟨carry.collars, homes_shoal x.toShoal⟩
  let B : b.Copies n := ⟨carry.collars, homes_shoal y.toShoal⟩
  obtain ⟨_,_,_,l⟩ := l
  let pos := (splits re x y).poses
  have first : Swivel e.d A.delta B.delta
      (a.pairInk b r (u+v) z) (A.copy.pairInk B.copy s (u+v) z) := by
    refine Swivel.passive e.d A.hop B.hop ?_
    have sq := A.fuse B pos
    refine iso_switch ?_ (IsoA.hom_isIso _) sq (cross w l _ z)
    exact (f.see U).map_isIso (IsoA.tensor A.hop B.hop).hom_isIso
  obtain ⟨_,l'⟩ := carry.swell l
  have second := skateSwivel e re' pool w
    ((A.upTo α).mp i) ((B.upTo β).mp j) ⟨_,_,_,l'⟩ k z
  simpa [← IsoA.trans_assoc] using first.trans second

end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
