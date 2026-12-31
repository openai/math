module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus

/-! # Bare focus -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}

abbrev Starlight.bare (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c) :=
  Objective.bare (f.years I) U F m c

variable {c : Seal.Mode}
local notation "O" => f.bare U F m c
local notation "s" => f.setting U

namespace StarFinder


abbrev rowIso (b : (O).fol.Bound) (x : (O).Seed) (p : (O).Token) (h : (O).fol.roll.live x p) :=
  (s).plan.totalIso _ ((s).ok (Folio.wire b x p h))

@[instance_reducible]
def liner (b : (O).fol.Bound) : (O).fol.Liner s where
  bound := b
  view := .id _
  mask _ := ()
  row x p h := (rowIso b x p h).hom

end StarFinder

structure StarFinder (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c : Seal.Mode) where
  bound : (f.bare U F m c).fol.Bound
  ready : (coinEye _ (StarFinder.liner bound)).Ready

namespace StarFinder
variable (b : StarFinder f U F m c)

abbrev focus (b : StarFinder f U F m c) : Focus O :=
  ⟨liner b.bound,b.ready⟩

abbrev snapIso (x : (O).Seed) (p : (O).Token) (h : (O).fol.roll.live x p) :
    IsoA (b.focus.Γ p ((O).gen.obj x)) (f.see U (b.focus.full x p h)) :=
  (b.ready.snap x p h).trans (rowIso b.bound x p h)

omit [Db.Law] in
lemma tracks (b : (O).fol.Bound) : (liner b).Tracks where
  scale := AF.scales_id _
  split _ _ _ := ⟨_,(rowIso _ _ _ _).hom_inv⟩
  ray _ _ _ _ _ _ := (s).plan.totalMap_hom ..
  stroke _ _ _ _ := (s).plan.totalMap_hom ..


lemma sharp : b.focus.Sharp := tracks _


end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
