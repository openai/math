module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Collect
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Photo.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Metered
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Recipe.Bonus
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cut
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Photo.Morsel

/-!
# Wages at a slit in a pair frame
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false

open Tide Stereo

variable [Serre.Available.{0}]

namespace Photo.Slide
variable {x y u : Photo f U m} {p : Portion U (f.lamp m)}

lemma range_l (d : Slide x u) (sp : x.toSlate.Splits y.toSlate)
    (h : (x.twice y.uncover).range = p (x.w+y.w) _) :
    (f.see U).sub (d.entry ⊗ₐ aid _).range =
      (u.fuse y.toSlate).pull (p (u.w+y.w) _) := by
  rw [← d.width]
  rcases x with ⟨a,_,_,_,_⟩
  rcases u with ⟨b,_,_,_,_⟩
  have e : a = b := d.slate
  subst b
  rw [twiceRange] at h
  erw [← h, sp.fuse.monic.pull_push]
  rfl

lemma range_r (d : Slide y u) (sp : x.toSlate.Splits y.toSlate)
    (h : (x.uncover.twice y).range = p (x.w+y.w) _) :
    (f.see U).sub (aid _ ⊗ₐ d.entry).range =
      (x.fuse u.toSlate).pull (p (x.w+u.w) _) := by
  rw [← d.width]
  rcases y with ⟨a,_,_,_,_⟩
  rcases u with ⟨b,_,_,_,_⟩
  have e : a = b := d.slate
  subst b
  rw [twiceRange] at h
  erw [← h, sp.fuse.monic.pull_push]
  rfl

end Photo.Slide

variable [Metered] [Db.Law] {t : Twin}
    {p : (f.years I).Buttons} {s : ℕ → ℕ} {Z : Type}
    {c d : Seal.Mode} {τ : XP.Narrow (f.years I)} {k : ℚ}
    (re : Ready U p s t m) (hi : f.W.Inert) (e : Echo U f.W)
    (r : Recipe U (f.lamp m) Z) (wide : Qty → Prop) (σ : Strait t)

include re hi e

lemma weld_left
    (back : τ.Backed U t.fx k m p s)
    {x : MoonFinder f U t.fx m c τ k} {l : Lens x.focus}
    (y : StarFinder f U t.fy m d)
    {a : (f.paid U t.fx m c τ k).Scope} {b : (f.bare U t.fy m d).Scope}
    (i : a.Eye) (j : b.Eye)
    {u : Photo f U m} (g : Photo.Slide (l.shot i) u) :
    (f.see U).sub (g.entry ⊗ₐ aid _).range =
      (u.fuse (y.focus.rootSlate j)).pull
        ((r.bonus wide σ.left k x.fiber).cut (u.w+j.w) i.fee _) := by
  obtain ⟨_,v,_⟩ := Metered.coupon (b := x) hi re.l back
  have h := i.ok.live
  have f := j.ok.live
  exact g.range_l (p := fun q => (r.bonus wide σ.left k x.fiber).cut q i.fee)
    (y := y.lens.shot j) (snap_split re l y.lens h f h.white f)
    (captures_left re r wide e σ x l y v h f)

lemma weld_right
    (back : τ.Backed U t.fy k m p s)
    (x : StarFinder f U t.fx m c)
    {y : MoonFinder f U t.fy m d τ k} {l : Lens y.focus}
    {a : (f.bare U t.fx m c).Scope} {b : (f.paid U t.fy m d τ k).Scope}
    (i : a.Eye) (j : b.Eye)
    {u : Photo f U m} (g : Photo.Slide (l.shot j) u) :
    (f.see U).sub (aid _ ⊗ₐ g.entry).range =
      ((x.focus.rootSlate i).fuse u.toSlate).pull
        ((r.bonus wide σ.right k y.fiber).cut (i.w+u.w) j.fee _) := by
  obtain ⟨_,v,_⟩ := Metered.coupon (b := y) hi re.r back
  have h := i.ok.live
  have f := j.ok.live
  exact g.range_r (p := fun q => (r.bonus wide σ.right k y.fiber).cut q j.fee)
    (x := x.lens.shot i) (snap_split re x.lens l h f h f.white)
    (captures_right re r wide e σ x y l v h f)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
