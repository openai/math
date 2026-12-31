module

public import OAI.NumberTheory.Langlands.LocalRecipe.Tail
public import OAI.NumberTheory.Langlands.FB.FBTensor
import OAI.NumberTheory.Langlands.ULPlan.TensorFun

/-!
# Zooming tensor functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace LocalRecipe

open CategoryTheory.Langlands

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable (R : LocalRecipe U C)
variable [Serre.Available.{max u v}]

variable {X Y Z : ∀ i, FB (C i)}

def zoomIso (hx : R.ZoomOK X) (hy : R.ZoomOK Y) (e : ∀ i, IsoA (X i) (Y i)) :
    IsoA (R.zoom X hx) (R.zoom Y hy) where
  hom := R.zoomMap hx hy (fun i => (e i).hom)
  inv := R.zoomMap hy hx (fun i => (e i).inv)
  hom_inv := by rw [← zoomMap_seq]; simp only [IsoA.hom_inv, zoomMap_aid]
  inv_hom := by rw [← zoomMap_seq]; simp only [IsoA.inv_hom, zoomMap_aid]

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)] [LocalLimitsKit.{u,v}]

section

variable (hx : R.ZoomOK X) (hy : R.ZoomOK Y) (hz : R.ZoomOK Z)

theorem down_zoom_tensor {d k : ℝ} (h : d ≤ k) :
    down (R.zoom X hx ⊗ₒ R.zoom Y hy) h =
      R.plan.map _ _ (fun i => down (X i ⊗ₒ Y i) (R.depth_mono i h)) := by
  change (down _ h ⊗ₐ down _ h) = _
  rw [down_zoom, down_zoom, ← ULPlan.map_tensor]
  rfl

def zoomTensorIso (e : ∀ i, IsoA (X i ⊗ₒ Y i) (Z i)) :
    IsoA (R.zoom X hx ⊗ₒ R.zoom Y hy) (R.zoom Z hz) :=
  FB.mkIso
    (fun d => R.plan.iso _ _ (fun i => (win (R.depth i d)).iso (e i)))
    (by
      intro d k h
      rw [down_zoom_tensor, down_zoom, ULPlan.iso_hom, ULPlan.iso_hom,
        ← ULPlan.map_seq, ← ULPlan.map_seq]
      exact R.plan.map_congr _ _ (fun i => down_nat (e i).hom (R.depth_mono i h)))

def zoomToTensor (f : ∀ i, Mor (Z i) (X i ⊗ₒ Y i)) :
    Mor (R.zoom Z hz) (R.zoom X hx ⊗ₒ R.zoom Y hy) :=
  FB.mkMor
    (fun d => R.plan.map _ _ (fun i => (win (R.depth i d)).map (f i)))
    (by
      intro d k h
      rw [down_zoom_tensor, down_zoom,
        ← ULPlan.map_seq, ← ULPlan.map_seq]
      exact R.plan.map_congr _ _ (fun i => down_nat (f i) (R.depth_mono i h)))

end

private def winST {B D : Ac} [SemTensor B] [Abel D] [TauDepth D] [Measured D]
    [LocalCore D] [SemTensor D] [TailTensor D] (F : STFun B (FB D)) (d : ℝ) :
    STFun B D where
  toAF := F.toAF.seq (win d)
  mul x y := (win d).iso (F.mul x y)
  mul_nat f g := congrArg (win d).map (F.mul_nat f g)
  assoc x y z := congrArg (win d).map (F.assoc x y z)
  braid x y := congrArg (win d).map (F.braid x y)

variable {B : Ac}

section

variable [SemTensor B] (F : ∀ i, STFun B (FB (C i))) (ok : ∀ x, R.ZoomOK (fun i => F i x))

private def winZoomST (d : ℝ) : STFun B R.cat :=
  R.plan.intoST (fun i => winST (F i) (R.depth i d)) (fun x => (ok x).moderate d)

@[instance_reducible]
def zoomFromST : STFun B (FB R.cat) where
  toAF := R.zoomFrom (fun i => (F i).toAF) ok
  mul x y := R.zoomTensorIso (ok x) (ok y) (ok _) (fun i => (F i).mul x y)
  mul_nat f g := by exact FB.ext fun d => (winZoomST R F ok d).mul_nat f g
  assoc x y z := by exact FB.ext fun d => (winZoomST R F ok d).assoc x y z
  braid x y := by exact FB.ext fun d => (winZoomST R F ok d).braid x y

end

theorem win_zoomTensorIso (hx : R.ZoomOK X) (hy : R.ZoomOK Y) (hz : R.ZoomOK Z)
    (e : ∀ i, IsoA (X i ⊗ₒ Y i) (Z i)) (d : ℝ) :
    (win d).map (R.zoomTensorIso hx hy hz e).hom =
      R.plan.map _ _ (fun i => (win (R.depth i d)).map (e i).hom) := rfl

variable [Tensor B] (F : ∀ i, TFun B (FB (C i))) (ok : ∀ x, R.ZoomOK (fun i => F i x))

private theorem right (x : B) :
    R.zoom _ (ok x) ◁ₐ R.zoomMap R.zoomOK_unit (ok (tUnit B)) (fun i => (F i).unit.hom) ≫ₐ
    (R.zoomTensorIso (ok x) (ok (tUnit B)) (ok _) (fun i => (F i).mul _ _)).hom ≫ₐ
    R.zoomMap (ok _) (ok x) (fun i => (F i).map (tRUnit x).hom) = (tRUnit _).hom := by
  apply (tRUnit (R.zoom _ (ok x))).inv_isIso.cancel_left.mp
  rw [IsoA.inv_hom]
  refine FB.ext fun d => ?_
  simp only [AF.map_seq, FB.win_tRUnit_inv, FB.win_tensor_map, AF.map_aid,
    win_zoomMap, win_zoomTensorIso]
  rw [← map_winTail, ← ULPlan.map_whiskerLeft]
  erw [← ULPlan.map_seq, ← ULPlan.map_seq, ← ULPlan.map_seq]
  rw [← ULPlan.map_aid]
  refine R.plan.map_congr _ _ fun i => ?_
  exact congrArg (win (R.depth i d)).map
    ((congrArg ((tRUnit _).inv ≫ₐ ·) ((F i).runit x)).trans (IsoA.inv_hom _))

private theorem left (x : B) :
    R.zoomMap R.zoomOK_unit (ok (tUnit B)) (fun i => (F i).unit.hom) ▷ₐ R.zoom _ (ok x) ≫ₐ
    (R.zoomTensorIso (ok (tUnit B)) (ok x) (ok _) (fun i => (F i).mul _ _)).hom ≫ₐ
    R.zoomMap (ok _) (ok x) (fun i => (F i).map (tLUnit x).hom) = (tLUnit _).hom := by
  apply (tLUnit (R.zoom _ (ok x))).inv_isIso.cancel_left.mp
  rw [IsoA.inv_hom]
  refine FB.ext fun d => ?_
  simp only [AF.map_seq, FB.win_tLUnit_inv, FB.win_tensor_map, AF.map_aid,
    win_zoomMap, win_zoomTensorIso]
  rw [← map_winTail, ← ULPlan.map_whiskerRight, ← ULPlan.map_tBraid_hom]
  erw [← ULPlan.map_seq, ← ULPlan.map_seq, ← ULPlan.map_seq, ← ULPlan.map_seq]
  rw [← ULPlan.map_aid]
  refine R.plan.map_congr _ _ fun i => ?_
  exact congrArg (win (R.depth i d)).map
    ((congrArg ((tLUnit _).inv ≫ₐ ·) ((F i).lunit x)).trans (IsoA.inv_hom _))

/-- Zooming a tensor functor. On each window, all the morphisms including the
constraints are given definitionally by `R.plan.map` on the corresponding
morphisms at the input stages. -/
@[instance_reducible]
def zoomFromT : TFun B (FB R.cat) where
  toSTFun := R.zoomFromST (fun i => (F i).toSTFun) ok
  unit := R.zoomIso R.zoomOK_unit (ok _) (fun i => (F i).unit)
  lunit := by exact left R F ok
  runit := by exact right R F ok

end LocalRecipe

end OAI.NumberTheory.Langlands
