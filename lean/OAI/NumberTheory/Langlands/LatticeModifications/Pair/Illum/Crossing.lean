module
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plain

/-! # Crossing Bare Lens horizons -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory DG
variable {I : Type} [Serre.Available.{0}]

/-- Bare horizontal crossing of rate 1. -/
structure Crossing (f : Starlight) (U : UFrame I) where
  F : Face
  m : f.records I
  G : Face
  n : f.records I
  p : (f.years I).Buttons
  s : ℕ → ℕ
  c : Seal.Mode
  d : Deck U
  d' : Deck U
  old : (f.years I).Age U p s d F m
  new : (f.years I).Age U p s d' G n
  aug : Theme.Records.Augment U F m G n 1
  admits : ((f.years I).stage U).Admits c F G n

namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)

abbrev left := f.bare U r.F r.m r.c
abbrev right := f.bare U r.G r.n r.c
abbrev go : r.left.venue.C ⟶ r.right.venue.C :=
  (f.years I).next U r.c r.F r.m r.G r.n
abbrev A [Db.Law] := StarFinder f U r.F r.m r.c
abbrev B [Db.Law] := StarFinder f U r.G r.n r.c

theorem admission [DayLaw] :
    ((f.years I).stage U).Admission r.c r.F r.m r.G r.n 1 :=
  ⟨r.old.sale _ r.new r.aug,r.admits⟩

end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
