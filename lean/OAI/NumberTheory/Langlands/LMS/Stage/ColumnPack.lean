module

public import OAI.NumberTheory.Langlands.LMS.Builder
public import OAI.NumberTheory.Langlands.LMS.AtlasPack

/-!
# Passive column cylinders in local coordinates

The joint pairing row is framed by the product of its frames.
We read left or right extension of a cut via the room. This
gives ordinary left or right tensor on points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open Arrows Rows

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
variable [AtlasTheorem]

/-- Describe what the atlas sees of a local cut by its reading, or
equivalently by the lift to the room. -/
theorem AtlasBridge.read_iff
    {D : Ac.{0}} {view : Rows.View C D} {U : Stage C n} {T : Atlas n D}
    (b : U.AtlasBridge view T)
    {X : D} {A} (j : view.Frame X A)
    {g : T.gen.Indicators} {w : ∀ i, (T.loc i).Windows}
    {i : I} (Q : (T.present g w).Room (T.station g w) i X)
    {s t} (z : Sb ((w i).win X s t)) (x : U.L i A) :
    ((w i).lens s t).read (X := X) z = (b.loc i).pack j x ↔ Q.lift z = b.asRoom j Q x := by
  rw [← ((w i).isometry_readLocal Q).injective.eq_iff, (w i).readLocal_read]
  rfl

variable [AtlasTheory] (U : Stage C n)

abbrev hall {g : Grade C} (i : I) (X : block g) := (U.table g).ar.Room (U.table g).stationary i X

abbrev see {g : Grade C} {X : block g} {A} (j : Frame X A) {i} (Q : U.hall i X) : U.L i A ≃o Q :=
  (U.link g).asRoom j Q

variable [Scene.LiftTheorem] [AR.FillTheorem] {g h : Grade C}
    {X : block g} {P : block h} {A B} (j : Frame X A) (k : Frame P B)
    {i} (Q : U.hall i X) (R : U.hall i P)
    (S : U.hall i ((U.column g P).left.row X))
    {s t : ℝ}

theorem left_see
    (z : Sb ((U.table g).ar.win i X s t)) (x : U.L i A)
    (h : Q.lift z = U.see j Q x) :
    S.lift ((U.column g P).left.winSub i z) =
      U.see (j.tensor k) S ((U.L i).mul x 0) := by
  refine ((U.link _).read_iff (j.tensor k) S _ _).mp ?_
  exact ((U.leftCyl g P).tracks_ar.read_winSub i z).trans <|
    (congrArg _ (((U.link g).read_iff j Q z x).mpr h)).trans <| U.leftCyl_pack_loc i j k x

theorem right_see
    (z : Sb ((U.table h).ar.win i P s t)) (y : U.L i B)
    (e : R.lift z = U.see k R y) :
    S.lift ((U.column g P).rightWin i X z) =
      U.see (j.tensor k) S ((U.L i).mul 0 y) := by
  refine ((U.link _).read_iff (j.tensor k) S _ _).mp ?_
  exact ((U.rightCyl X h).tracks_ar.read_winSub i z).trans <|
    (congrArg _ (((U.link h).read_iff k R z y).mpr e)).trans <| U.rightCyl_pack_loc i j k y

omit [Scene.LiftTheorem] [AR.FillTheorem] in
theorem see_act (e : IsoA X X) (z : Sb ((U.table g).ar.win i X s t)) (x : U.L i A)
    (hz : Q.lift z = U.see j Q x) :
    Q.lift (((((U.table g).ar.win i).map e.hom).seg s t).push z) =
      U.see j Q ((U.L i).act (j.mapIso j e) x) := by
  refine ((U.link _).read_iff j Q _ _).mp ?_
  exact ((((U.table g).loc i).windows.lens s t).read_tr e z).trans <|
    (congrArg _ (((U.link _).read_iff j Q z x).mpr hz)).trans <|
      (((U.link g).loc i).pack_act j j e x).symm

end OAI.NumberTheory.Langlands.LMS.Stage
