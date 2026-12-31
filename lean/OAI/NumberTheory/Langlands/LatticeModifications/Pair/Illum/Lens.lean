module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album

/-! # Passive wires for viewer observations -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

structure ReelCell (g : Focus O) (p : O.Token) (h : O.fol.roll.live O.root p) where
  wire : f.A U
  ι : Mor wire (g.full O.root p h)
  read : IsoA (f.see U wire) (g.Γ p O.seed)
  mono : ι.Monic
  via : read.hom ≫ₐ g.frame O.root p h = (f.see U).map ι

structure Lens (g : Focus O) where
  cells (p : O.Token) (h : O.fol.roll.live O.root p) : ReelCell g p h

namespace Lens
variable {g : Focus O} (r : Lens g) {a : O.Scope} (i : a.Eye)

abbrev cell := r.cells i.p i.live
abbrev wire := (r.cell i).wire
abbrev ι := (r.cell i).ι
abbrev read := (r.cell i).read

lemma via : (r.read i).hom ≫ₐ g.col i = (f.see U).map (r.ι i) :=
  (r.cell i).via

@[instance_reducible]
def album (a : O.Scope) : Album (f.see U) O.C a.Eye where
  seed := O.seed
  view i := g.Γ i.p
  wire := r.wire
  read := r.read

end Lens

namespace StarFinder
variable {c : Seal.Mode} (b : StarFinder f U F m c)

@[instance_reducible]
def lens : Lens b.focus where
  cells p h := {
    wire := b.focus.full _ p h
    ι := aid _
    read := (b.snapIso _ _ h).symm
    mono := (IsoA.refl _).hom_monic
    via := ((b.snapIso _ _ h).inv_hom).trans (AF.map_aid _ _).symm
  }

end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
