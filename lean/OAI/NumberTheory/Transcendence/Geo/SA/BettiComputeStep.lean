module

public import OAI.NumberTheory.Transcendence.Geo.SA.FramePresent
public import OAI.NumberTheory.Transcendence.Geo.SA.FrameSpace
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Free

/-! # Computing Betti cohomology of cells and spaces

We now specialize the cell dévissage and restriction-transfer
machinery to the semialgebraic test frame. To get a cell whose
realization acts on these tests, we use the category of spaces with
semialgebraic coordinates and semialgebraic maps.
We have to show a cell lifts to this category if given semialgebraic
presentation data of its realization. This doesn't require the
original ambient category to lift, and the lift itself is only needed
in correctness arguments, not algorithmically. We exploit faithfulness
of the functor forgetting down to topological spaces, and effectiveness
of the given differential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Betti Geo
open scoped BettiEff

structure Obj where
  space : TopCat.{0}
  [coord : SACoord space]
  [code : SACode space]

attribute [instance] Obj.coord Obj.code

instance : Category Obj where
  Hom X Y := {f : C(X.space, Y.space) // SA ∅ f}
  id _ := ⟨.id _, SA.self⟩
  comp f g := ⟨g.val.comp f.val, g.property.comp f.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev forgetSpace : Obj ⥤ TopCat.{0} where
  obj := Obj.space
  map f := TopCat.ofHom f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forgetSpace.Faithful :=
  ⟨fun h => Subtype.ext (congrArg TopCat.Hom.hom h)⟩

abbrev tests : Obj ⥤ SSet.{0} where
  obj X := saK X.space
  map f := mapK f.val f.property
  map_id _ := rfl
  map_comp _ _ := rfl

def includeTests : tests ⟶ singDiagram forgetSpace where
  app X := incK X.space
  naturality _ _ _ := rfl

variable [ESATheory] [SATopology] [FreeAbAPI]

lemma present_lifted :
    Can (ALL (X : Cell Obj) [ERep X.ι],
      cellSAData X forgetSpace ⟶ₑ goal X forgetSpace) := by
  eff_intro' X +_
  have h (i) : Restriction (SS.frameMap (includeTests.app (X.X i))) := by
    have hi : Eff i := Can.of_finData (by eff_nested; eff) i
    exact restriction (forgetSpace.obj (X.X i)) (by eff_nested; eff)
  eff_apply present_cell _ X tests _ includeTests h
  · eff
  · eff
  · eff_intro i
    eff_change frData (fr (forgetSpace.obj (X.X i))) ∧ₑ
      model (fr (forgetSpace.obj (X.X i)))
    eff
  · eff_intro' A i j
    eff_apply BettiEff.via_act _ forgetSpace _ _ A (X.d i j) <;> eff

omit [SATopology] in
lemma arrow_lift (X Y : Obj)
    (hx : Can (spaceData (forgetSpace.obj X)))
    (hy : Can (spaceData (forgetSpace.obj Y)))
    (z : forgetSpace.obj X ⟶ℤ forgetSpace.obj Y) (hz : Eff z) :
    ∃ d, ZArrow.mapZ forgetSpace d = z := by
  refine (FreeAbelianGroup.mem_range_map forgetSpace.map z).mpr fun f hf => ?_
  have : Can (esa f.hom) :=
    (Can.of_finData (ι := ↥z.support) (by eff) ⟨f,hf⟩ : Eff f)
  exact ⟨⟨f.hom,show SA ∅ f.hom by esa_sa⟩, rfl⟩

omit [ESATheory] [SATopology] [FreeAbAPI] in
private lemma goal_d_congr (X : Cell TopCat.{0}) [r : ERep X.ι]
    (code : ∀ i, SACode (X.X i)) (d p q)
    (h : X.d = d) :
    @goal _ _ X (𝟭 _) r code =
      @goal _ _ (.mk X.ι X.deg X.X d p q) (𝟭 _) r code := by
  subst d
  rfl

theorem present_singular :
    Can (BDiag C F, ESING C F X, goal X F) := by
  eff_intro' C F X +_
  let T (i : X.ι) : Obj := { space := F.obj (X.X i) }
  have lift (i j : X.ι) :
      ∃ d : T i ⟶ℤ T j, ZArrow.mapZ forgetSpace d = (X.map F).d i j := by
    have ei : Eff i := Can.of_finData (by eff_nested; eff) i
    have ej : Eff j := Can.of_finData (by eff_nested; eff) j
    exact arrow_lift (T i) (T j)
      (show Can (spaceData (F.obj (X.X i))) by eff_nested; eff)
      (show Can (spaceData (F.obj (X.X j))) by eff_nested; eff)
      _ (show Can (esaZ F (X.d i j)) by eff_nested; eff)
  choose d hd using lift
  let Y : Cell Obj := {
    ι := X.ι
    deg := X.deg
    X := T
    d := d
    d_deg := by
      intro i j h
      apply ZArrow.mapZ_injective forgetSpace
      rw [hd, ZArrow.mapZ_zero]
      exact (X.map F).d_deg i j h
    dd := by
      intro i k
      apply ZArrow.mapZ_injective forgetSpace
      simp only [ZArrow.mapZ_sum,ZArrow.mapZ_comp,hd,ZArrow.mapZ_zero]
      exact (X.map F).dd i k }
  have he : goal X F = goal Y forgetSpace := by
    rw [goal_map X F, goal_map Y forgetSpace]
    exact goal_d_congr (X.map F) _
      (Y.map forgetSpace).d (Y.map forgetSpace).d_deg (Y.map forgetSpace).dd
      (funext fun i => funext fun j => (hd i j).symm)
  rw [he]
  eff_apply present_lifted Y
  eff_split
  · eff_change finData X.ι
    eff
  eff_split
  · eff_change INPUT i, spaceData (F.obj (X.X i))
    eff
  eff_split
  · eff_change getE X.deg
    eff
  eff_change INPUT i j : X.ι, getE (ZArrow.mapZ forgetSpace (d i j))
  eff_intro i j
  rw [hd]
  eff_change esaZ F (X.d i j)
  eff

lemma compute_cell :
    Can (BDiag C F, ESING C F X, frHData (SS.cellFrame X (singDiagram F))) := by
  eff_intro' C F X +_
  eff_apply present_compute
  eff_apply present_singular
  eff

end OAI.NumberTheory.Transcendence.Effective.FramePerf

namespace OAI.NumberTheory.Transcendence.Effective
open Betti Geo FramePerf

theorem BettiCompute.assemblyStep [ESATheory] [SATopology] [FreeAbAPI] : BettiCompute where
  int_space := by
    eff_intro' X +_
    eff_apply fr_int (SS.frame (sing X))
    eff_apply compute_space
    eff
  field_space := by
    eff_intro' X K +_
    eff_apply fr_field (SS.frame (sing X)) K
    · eff_apply compute_space
      eff
    · eff
  finite_space := by
    eff_intro' X A +_ +_
    eff_apply compute_space X eff_snd A <;> eff
  int_cell := by
    eff_intro' C F X +_
    eff_apply fr_int (SS.cellFrame X (singDiagram F))
    eff_apply compute_cell
    eff
  field_cell := by
    eff_intro' C F X K +_
    eff_apply fr_field (SS.cellFrame X (singDiagram F)) K
    · eff_apply compute_cell
      eff
    · eff
  finite_cell := by
    eff_intro' C F X A +_ +_
    eff_apply compute_cell C F X eff_snd A <;> eff

end OAI.NumberTheory.Transcendence.Effective
