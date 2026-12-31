module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Row

/-!
# Alignment of unit slates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false
open Tide Stereo

variable [Serre.Available.{0}] {p : (f.years I).Buttons} {s : ℕ → ℕ}
  {F : Face} {x y x' y' : Slate f U m} {v w : Qty}

/-- A hardy path between unit slates of the same width. -/
structure Scud (F : Face) (v : Qty) (x x' : Slate f U m) where
  arrow : x.Change x'
  start : x.Clicks F v
  stop : x'.Clicks F v
  path : Slate.Skates F True v x x' arrow

lemma scud [Coast] (h : Primed U p s F m) (a : x.Clicks F v) (b : x'.Clicks F v) :
    Nonempty (Scud F v x x') := by
  obtain ⟨i,path⟩ := h.punt a.choose_spec b.choose_spec
  refine ⟨x.changeOf x' i,a,b,?_⟩
  rw [Slate.Skates, Slate.meal_of]
  exact path

variable {t : Twin} {Z : Type} {r : Recipe U (f.lamp m) Z} {wide : Qty → Prop}
    (a : Scud t.fx v x x') (b : Scud t.fy w y y')

lemma Scud.swivel
    (e : Echo U f.W) (h : Ready U p s t m)
    (sw : Switching (m.station U t.face) t r wide)
    (q : wide (v+w)) (z : Z) :
    Swivel e.d a.arrow b.arrow
      (x.pairInk y r (v+w) z) (x'.pairInk y' r (v+w) z) :=
  Slate.skateSwivel e h ⟨sw,fun _ => stamina h⟩ q a.path b.path
    ⟨_,_,_,joint_click h a.start.choose_spec b.start.choose_spec⟩
    ⟨_,_,_,joint_click h a.stop.choose_spec b.stop.choose_spec⟩ z

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
