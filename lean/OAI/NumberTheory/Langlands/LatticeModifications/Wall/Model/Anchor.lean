module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reindex

/-!
# Anchor over reindexed model
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

namespace Model.Map
variable {O P : Layer S} {T U : Trait S}
  {M : Model P U} {N : Model O T}

lemma special_pullback (f : M.Map N)
    (sq : IsPullback f.map M.map N.map f.layer.map) :
    IsPullback f.special.map M.special.map N.special.map f.layer.sp := by
  have a : IsPullback M.spIncl M.special.map M.map P.spIncl := pb.isPullback ..
  have b : IsPullback N.spIncl N.special.map N.map O.spIncl := pb.isPullback ..
  refine IsPullback.of_right ?_ f.special.over b
  rw [f.comm]
  exact a.paste_horiz sq

end Model.Map

namespace Model
variable {l m : ℕ} {T : Trait S} (M : Model (Layer.plain S l) T)

abbrev atop (le : l ≤ m) :=
  M.reindex ((Layer.plain S m).forgetPlain le) rfl

abbrev stem (le : l ≤ m) : (M.atop le).Map M :=
  M.reindexMap _ _

lemma stem_pullback (le : l ≤ m) :
    IsPullback (M.stem le).special.map (M.atop le).special.base M.special.base
      (S.forget (ENat.natCast_le_natCast.mpr le)) := by
  have h := (M.stem le).special_pullback (M.reindex_square _ _)
  have i : IsPullback ((Layer.plain S m).forgetPlain le).sp (Layer.plain S m).spBase
      (Layer.plain S l).spBase (S.forget (ENat.natCast_le_natCast.mpr le)) := by
    exact .of_vert_isIso ⟨rfl⟩
  exact h.paste_vert i

variable (r : Reed S) (h : l ≤ r.level)

/-- Lift of projection along `atop`. -/
def anchor : (M.lug.twist r h).space ⟶ (M.atop h).special.space :=
  (M.stem_pullback h).lift (M.lug.twistMap h) ((M.lug.twist r h).map ≫ r.base)
    (M.lug.twist_pullback h).w

@[reassoc] lemma anchor_stem :
    M.anchor r h ≫ (M.stem h).special.map = M.lug.twistMap h :=
  (M.stem_pullback h).lift_fst ..

@[reassoc] lemma anchor_base :
    M.anchor r h ≫ (M.atop h).special.base = (M.lug.twist r h).map ≫ r.base :=
  (M.stem_pullback h).lift_snd ..

lemma anchor_pullback :
    IsPullback (M.anchor r h) (M.lug.twist r h).map (M.atop h).special.base r.base := by
  refine IsPullback.of_right ?_ (M.anchor_base r h) (M.stem_pullback h)
  rw [anchor_stem]
  exact M.lug.twist_pullback h

lemma anchor_equivariant :
    (M.lug.twist r h).act.Equivariant (M.atop h).special.act (M.anchor r h) := by
  refine .of_two (M.stem_pullback h) (M.stem h).special.equivariant
    (M.atop h).special.equivariant_base ?_ ?_ le_rfl
  · rw [anchor_stem]
    exact M.lug.twist_equivariant h
  · rw [anchor_base]
    exact (M.lug.twist r h).equivariant.trans r.e

end Model

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
