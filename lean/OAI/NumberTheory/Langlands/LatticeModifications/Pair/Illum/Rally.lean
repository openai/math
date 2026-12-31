module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dive
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf

/-!
# Auction kernel formulas on white eyes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Hold Stereo Tide

variable [Serre.Available.{0}] [Db.Law] {Z : Type} {r : Recipe U (f.lamp m) Z} {wide : Qty → Prop}
variable {p : (f.years I).Buttons} {d : ℕ → ℕ} {F : Face} {O : Objective (f.years I) U F m}
  {a : O.Scope}

lemma Focus.clicks (g : Focus O) (s : Primed U p d F m)
    (i : a.Eye) (white : F.White i.w) :
    (g.rootSlate i).Clicks F i.w :=
  ⟨_,g.wave s.staff i white⟩

section
variable {t : Twin} (re : Ready U p d t m)
  {O : Objective (f.years I) U t.fx m} {P : Objective (f.years I) U t.fy m}
  {g : Focus O} {h : Focus P}
  {a : O.Scope} {b : P.Scope}

include re

lemma Focus.splits (g : Focus O) (h : Focus P)
    (i : a.Eye) (j : b.Eye) (wi : t.fx.White i.w) (wj : t.fy.White j.w) :
    (g.rootSlate i).Splits (h.rootSlate j) :=
  Slate.splits re (g.clicks re.l i wi).floats (h.clicks re.r j wj).floats

lemma Badge.auction (bd : Badge t r wide) (x : Lens g) (y : Lens h)
    (i : a.Eye) (j : b.Eye)
    (wi : t.fx.White i.w) (wj : t.fy.White j.w) (w : wide (i.w+j.w))
    (z : Z) :
    stepBank U _ ((x.shot i).kernel (y.shot j) r z) 0 :=
  bd.kernel _ _ w (g.clicks re.l i wi) (h.clicks re.r j wj) z

lemma Soak.auction (so : Soak t.face r wide) (x : Lens g) (y : Lens h)
    (i : a.Eye) (j : b.Eye)
    (wi : t.fx.White i.w) (wj : t.fy.White j.w) (w : wide (i.w+j.w))
    (z : Z) :
    (f.see U).sub ((x.shot i).kernel (y.shot j) r z) =
      ((x.shot i).twice (y.shot j)).pull (r.k (i.w+j.w) _ z) :=
  so.kernel (S:=x.shot i) (T:=y.shot j) (y:=O.year i.p+P.year j.p) (mk:=m.mark t.face) (c:=1)
    (Focus.splits re g h i j wi wj).poses w
    (g.mul_wave h re.estate i j wi wj) _

end

section
variable {t : Twin} (re : Ready U p d t m)
  {c c' : Seal.Mode} (x : StarFinder f U t.fx m c) (y : StarFinder f U t.fy m c')
  {a : (f.bare U t.fx m c).Scope} {b : (f.bare U t.fy m c').Scope}

lemma Soak.bare (re : Ready U p d t m) (so : Soak t.face r wide)
    (i : a.Eye) (j : b.Eye)
    (wi : t.fx.White i.w) (wj : t.fy.White j.w) (w : wide (i.w+j.w))
    (z : Z) :
    (f.see U).sub ((x.lens.shot i).kernel (y.lens.shot j) r z) =
      ((x.focus.rootSlate i).fuse (y.focus.rootSlate j)).pull (r.k (i.w+j.w) _ z) := by
  rw [so.auction re _ _ _ _ wi wj w]
  change ((f.see U).map (aid _ ⊗ₐ aid _) ≫ₐ _).pull _ = _
  simp

end

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
