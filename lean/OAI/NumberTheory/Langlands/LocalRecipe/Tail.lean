module

public import OAI.NumberTheory.Langlands.LocalRecipe.Tensor
public import OAI.NumberTheory.Langlands.LocalLaw
public import OAI.NumberTheory.Langlands.LocalRecipe.Zoom

/-! # The tail product in local limits -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable (R : LocalRecipe U C)

theorem zoomOK_unit : R.ZoomOK (fun i => winUnit (C i)) :=
  ⟨1, Eventually.of_forall fun _ => Eventually.of_forall fun e => (TailTensor.evlen_unit e).le⟩

variable [Serre.Available.{max u v}]

@[instance_reducible]
def ribbon : FB R.cat := R.zoom _ R.zoomOK_unit

def tailMap (d : ℝ) (X : R.cat) : Mor X (X ⊗ₒ win d R.ribbon) :=
  R.plan.map _ _ fun i => winTail (R.depth i d) (X.rep i)

theorem tailMap_nat (d : ℝ) {X Y : R.cat} (f : Mor X Y) :
    f ≫ₐ R.tailMap d Y = R.tailMap d X ≫ₐ f ▷ₐ win d R.ribbon := by
  refine R.plan.natural (AF.id _) (tRight (win d R.ribbon)) (R.tailMap d) ?_ f
  intro X Y g
  change R.plan.map X Y g ≫ₐ R.tailMap d Y = R.tailMap d X ≫ₐ R.plan.map X Y g ▷ₐ _
  unfold tailMap
  rw [← ULPlan.map_whiskerRight, ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact R.plan.map_congr _ _ fun i => winTail_nat _ (g i)

variable [LocalLimitsKit.{u,v}]

instance : TailTensor R.plan.cat where
  rightExact X := tLeft_rightExact X
  tau_tensor t := R.step_tensor (fun i => R.depth i t)
  profile_tensor e X Y := R.products X Y (X ⊗ₒ Y) (Eventually.of_forall fun i =>
    Eventually.of_forall fun _ t => profile_tensor _ (X.rep i) (Y.rep i) t) e
  unit := R.ribbon
  evlen_unit e := R.evlen_of_ae e _ (fun _ => 1)
    (Eventually.of_forall fun i => Eventually.of_forall fun e =>
      (R.scale_win_one i e _).trans (TailTensor.evlen_unit e)) tendsto_const_nhds
  winTail := R.tailMap
  winTail_epi d X := by
    unfold tailMap
    apply ULPlan.map_epic
    exact Eventually.of_forall fun _ => winTail_epi _ _
  winTail_exact d X := by
    unfold tailMap
    rw [← R.map_tau]
    apply ULPlan.map_exact
    exact Eventually.of_forall fun _ => winTail_exact _ _
  winTail_nat d := R.tailMap_nat d
  winTail_triangle d X Y := by
    unfold tailMap
    rw [← ULPlan.map_whiskerRight, ← ULPlan.map_tAssoc_hom, ← ULPlan.map_tBraid_hom,
      ← ULPlan.map_seq, ← ULPlan.map_seq, ← ULPlan.map_whiskerLeft]
    exact R.plan.map_congr _ _ fun i => winTail_triangle _ (X.rep i) (Y.rep i)
  winTail_down h X := by
    unfold tailMap ribbon
    rw [down_zoom, ← ULPlan.map_whiskerLeft, ← ULPlan.map_seq]
    exact R.plan.map_congr _ _ fun i => winTail_down (R.depth_mono i h) (X.rep i)

theorem winUnit_zoom :
    winUnit R.cat = R.zoom _ R.zoomOK_unit := rfl

@[simp] theorem rep_win_unit (d : ℝ) (i : I) :
    (win d (winUnit R.cat)).rep i = win (R.depth i d) (winUnit (C i)) := rfl

theorem map_winTail (d : ℝ) (X : R.cat) :
    R.plan.map X (X ⊗ₒ win d (winUnit R.cat)) (fun i => winTail (R.depth i d) (X.rep i))
      = winTail d X := rfl

end OAI.NumberTheory.Langlands.LocalRecipe
