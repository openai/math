module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Blip

/-! # Raw movement on Eye -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F G : Face} {m n : f.records I}
variable {c d : Seal.Mode}
local notation "X" => f.bare U F m c
variable {a : (f.bare U F m c).Scope} {b : (f.bare U G n d).Scope}

open Cuisine Cuisine.Tide

abbrev Objective.Scope.Eye.batch (i : a.Eye) :=
  (X).fol.box (X).root i.p

example (i : a.Eye) :
    i.raw = meal U (f.lamp m) i.batch := rfl

abbrev Paddles (firm : Prop) (w : Qty)
    (i j : a.Eye) (δ : IsoA i.raw j.raw) :=
  f.Wnd U m F firm w i.batch j.batch δ

abbrev Dives (firm : Prop) (w : Qty)
    (i : a.Eye) (j : b.Eye) (δ : IsoA i.raw j.raw) :=
  ∀ e : climbs (f.years I) m n U i.batch,
    f.Wnd U n G firm w i.batch j.batch ((climb e).symm.trans δ)

namespace StarFinder
variable [Db.Law] (g : StarFinder f U F m c) (h : StarFinder f U G n d)

lemma meal_bundle (i : a.Eye) (j : b.Eye) (δ : IsoA i.raw j.raw) :
    (g.foot i).mealIso (h.foot j) (g.bundleWire h i j δ) = δ :=
  Slate.meal_of ..

lemma skates {firm w} {i j : a.Eye} {δ}
    (s : Paddles firm w i j δ) :
    Slate.Skates F firm w (g.foot i) (g.foot j) (g.bundleWire g i j δ) := by
  unfold Slate.Skates
  rw [meal_bundle]
  exact s

lemma up {firm w} {i : a.Eye} {j : b.Eye} {δ}
    (s : Dives firm w i j δ) :
    Slate.UpTo G firm w (g.foot i) (h.foot j) (g.bundleWire h i j δ) := by
  intro e
  rw [meal_bundle]
  exact s e

lemma bun_seq (i k : a.Eye) (j : b.Eye) (α : IsoA i.raw k.raw) (β : IsoA k.raw j.raw) :
    g.bundleWire h i j (α.trans β) =
      (g.bundleWire g i k α).trans (g.bundleWire h k j β) := by
  unfold bundleWire
  apply IsoA.ext
  simp

end StarFinder

lemma Dives.post {firm w} {i : a.Eye} {j k : b.Eye} {α β}
    (s : Dives firm w i j α) (t : Paddles firm w j k β) :
    Dives firm w i k (α.trans β) := by
  intro e
  erw [← IsoA.trans_assoc]
  exact Route.trans (s e) t


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
