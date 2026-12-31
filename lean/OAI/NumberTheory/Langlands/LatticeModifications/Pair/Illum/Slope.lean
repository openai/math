module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch

/-!
# Unary motions at a constant nominal width

`Slate.Skates`: a viewer change on full ambient read by a Tide path
(always Swarm at this width). `Slate.UpTo` adds a campaign enlargement first.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Cuisine.Tide

variable [Serre.Available.{0}]

abbrev Starlight.Wnd (f : Starlight) (U : UFrame I) (m : f.records I) (F : Face) (firm : Prop) (w : Qty) :=
  Current (m.station U F) (f.lamp m) firm (Swarm (m.station U F) w)

namespace Slate
variable {n : f.records I}

abbrev Change (s : Slate f U m) (t : Slate f U n) :=
  IsoA (f.see U s.full) (f.see U t.full)

def mealIso (s : Slate f U m) (t : Slate f U n) (α : s.Change t) :=
  s.solo.symm.trans (α.trans t.solo)

/-- A change reading a unary motion along Tide at one face and width. -/
def Skates (F : Face) (firm : Prop) (w : Qty) (s t : Slate f U m) (α : s.Change t) :=
  f.Wnd U m F firm w s.box t.box (s.mealIso t α)

/-- A change that, after the primitive enlargement to the target records,
reads a motion there. Parameter `F` is the target face. -/
def UpTo (F : Face) (firm : Prop) (w : Qty) (s : Slate f U m) (t : Slate f U n) (α : s.Change t) :=
  ∀ e : climbs (f.years I) m n U s.box,
    f.Wnd U n F firm w s.box t.box ((climb e).symm.trans (s.mealIso t α))

variable {o : f.records I} (s : Slate f U m) (t : Slate f U n) (u : Slate f U o)

lemma meal_refl : s.mealIso s (.refl _) = .refl _ := by simp [mealIso]

lemma meal_trans (α : s.Change t) (β : t.Change u) :
    s.mealIso u (α.trans β) = (s.mealIso t α).trans (t.mealIso u β) := by
  simp only [mealIso, IsoA.trans_assoc]
  rw [← IsoA.trans_assoc t.solo, IsoA.self_trans_symm, IsoA.refl_trans]

lemma meal_symm (α : s.Change t) :
    t.mealIso s α.symm = (s.mealIso t α).symm := IsoA.ext (by simp [mealIso])

def changeOf (g : IsoA (meal U (f.lamp m) s.box) (meal U (f.lamp n) t.box)) : s.Change t :=
  s.solo.trans (g.trans t.solo.symm)

lemma meal_of (g) : s.mealIso t (s.changeOf t g) = g := by
  simp only [mealIso, changeOf, IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.trans_refl]
  rw [← IsoA.trans_assoc]
  simp

lemma of_meal (α) : s.changeOf t (s.mealIso t α) = α := by
  simp only [mealIso, changeOf, IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.trans_refl]
  rw [← IsoA.trans_assoc]
  simp

section
variable {x y z : Slate f U m} {F firm w} {α : x.Change y} {β : y.Change z}

lemma Skates.symm (a : Skates F firm w x y α) : Skates F firm w y x α.symm := by
  unfold Skates
  rw [meal_symm]
  exact Tide.Route.symm a

lemma Skates.trans (a : Skates F firm w x y α) (b : Skates F firm w y z β) :
    Skates F firm w x z (α.trans β) := by
  unfold Skates
  rw [x.meal_trans y]
  exact Tide.Route.trans a b
end

end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
