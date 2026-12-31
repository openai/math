module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flick
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-! # Seed tunes in crossing -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory DG
variable {I : Type} [Serre.Available.{0}]
namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)
variable [DayLaw]

abbrev seeds := r.admission.includes.seeds r.F.plainHead.eff

theorem note [ClearFilmLaw] (s : f.Song I) :
    r.right.gen.map (r.seeds.map (r.left.note s)) = r.right.song s := by
  refine ClearFilmLaw.clear r.new.prod r.c _ _ (r.admission.includes.covers.mono ?_)
  intro i h
  exact ((Car.Twin.pure _ h _).regrade (sub_self _).symm).clone_eq


variable [Lab.BookLaw] [SealLaw]

def door : r.left.gen.post r.go.h ≅ r.right.gen.pre r.seeds :=
  r.admission.gen.some

@[instance_reducible]
def matinee : Matinee r.left.seed r.right.seed where
  play := acFunctor r.go.h
  atSeat := acIso (Graph.Rep.isoAt r.door r.left.root)

@[instance_reducible]
def passage [ClearFilmLaw] : Flick r.left r.right r.go where
  reel := r.matinee
  directs := ⟨Iso.refl r.go.h⟩
  sounds s := by
    rw [← r.note s]
    exact r.door.hom.naturality (r.left.note s)


end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
