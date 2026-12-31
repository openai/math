module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Row
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dive
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Badge from ready punch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Stereo

variable [Serre.Available.{0}] [Coast]
  {p : (f.years I).Buttons} {d : ℕ → ℕ} {t : Twin}

private lemma pearl_path {F} (pr : Primed U p d F m) : Diving f U m F True := by
  intro s u h
  obtain ⟨_,h⟩ := h
  obtain ⟨b,rfl,mark,valid,w,-⟩ := pr.anchor pr.retune h zero_lt_one
  let x : Pearl f U m F := ⟨b,mark,valid,w⟩
  obtain ⟨i,path⟩ := pr.punt w h
  refine ⟨x,x.slate.changeOf s i,rfl,?_⟩
  rw [Slate.Skates, Slate.meal_of]
  exact path

theorem Punch.badge {Z : Type} [GeneralizedBooleanAlgebra Z] (re : Ready U p d t m)
    (e : Echo U f.W) (hi : f.W.Inert)
    {r : Recipe U (f.lamp m) Z} {wide fee}
    (good : r.Good (m.station U t.face) wide fee)
    (sw : Switching (m.station U t.face) t r wide)
    (h : Punch t U m r wide) : Badge t r wide :=
  dive re e hi (soaks e hi good) h ⟨sw,fun _ => stamina re⟩
    (pearl_path re.l) (pearl_path re.r)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
