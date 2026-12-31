module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sees
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flick

/-! # Observing comparisons in the roll Heart -/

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
local notation "Y" => f.bare U G n d
variable {a : (f.bare U F m c).Scope} {b : (f.bare U G n d).Scope}

/-- Raw wire. -/
abbrev Objective.Scope.Eye.raw (i : a.Eye) : f.E U :=
  (X).fol.roll.obj (X).root i.p

namespace StarFinder
variable [Db.Law] (g : StarFinder f U F m c) (h : StarFinder f U G n d)
variable (i : a.Eye) (j : b.Eye)

abbrev snap : IsoA (g.focus.Γ i.p (X).seed) i.raw :=
  g.ready.snap (X).root i.p i.live
abbrev row : IsoA i.raw (f.see U (g.lens.wire i)) :=
  rowIso g.bound (X).root i.p i.live

abbrev bundleWire (δ : IsoA i.raw j.raw) :=
  (g.row i).symm.trans (δ.trans (h.row j))

abbrev Blip (r : Matinee (X).seed (Y).seed) (δ : IsoA i.raw j.raw) :=
  Spots r (g.focus.Γ i.p) (h.focus.Γ j.p) (g.snap i) (h.snap j) δ

lemma glows {r} {δ} (s : g.Blip h i j r δ) :
    (g.lens.album a).Glows (h.lens.album b) r i j (g.bundleWire h i j δ) :=
  Spots.adjust (g.row i) (h.row j) ((IsoA.hom_inv_seq ..).symm) s

end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
