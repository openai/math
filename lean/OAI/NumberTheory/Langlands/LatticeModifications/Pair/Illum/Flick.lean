module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Directs
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Glow

/-! # Pointed motion with tunes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F G H : Face} {m n l : f.records I}
variable {X : Objective (f.years I) U F m} {Y : Objective (f.years I) U G n}
variable {Z : Objective (f.years I) U H l}

/-- A pointed flick: earns a DMap, and takes annual tunes to annual tunes. -/
structure Flick (X : Objective (f.years I) U F m) (Y : Objective (f.years I) U G n)
    (d : X.venue.C ⟶ Y.venue.C) where
  reel : Matinee X.seed Y.seed
  directs : Directs reel d
  sounds (s) : reel.Sends (X.song s) (Y.song s)

namespace Flick
variable {d : X.venue.C ⟶ Y.venue.C} {q : Y.venue.C ⟶ Z.venue.C}
variable (p : Flick X Y d)

@[instance_reducible]
def refl (X : Objective (f.years I) U F m) : Flick X X (𝟙 _) where
  reel := .over (.refl _)
  directs := Directs.over ..
  sounds _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm

@[instance_reducible]
def seq (u : Flick Y Z q) : Flick X Z (d ≫ q) :=
  ⟨_,p.directs.seq u.directs,fun s => (p.sounds s).seq (u.sounds s)⟩

lemma turn [IsIso d] : ∃ u : Flick Y X (inv d), u.reel.Returns p.reel := by
  obtain ⟨_,h,g⟩ := p.directs.turn
  exact ⟨⟨_,h,fun s => (p.sounds s).back g⟩,g⟩

variable [Db.Law] {g : Focus X} {h : Focus Y} {a : X.Scope} {b : Y.Scope}

/-- Glows in setup. -/
abbrev Glow (r : Lens g) (s : Lens h) (i : a.Eye) (j : b.Eye)
    (δ : IsoA (f.see U (r.wire i)) (f.see U (s.wire j))) :=
  (r.album a).Glows (s.album b) p.reel i j δ

omit [Db.Law] in
lemma shift (x : X.C) (i : ℤ) :
    Nonempty (IsoA (p.reel.play (X.C.pack (X.C.shift x i)))
      (Y.C.pack (Y.C.shift (Y.C.unpack (p.reel.play (X.C.pack x))) i))) :=
  p.directs.shift x i

end Flick

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
