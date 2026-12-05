module

public import OAI.Yamabe.Surgery.ArcTorus.TubeParametrization
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.AtlasLocalCharts
public import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace OAI

/-! Smoothness and differentials of toTubeCoordinates. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.Surgery.ArcTorus.TubeCharts

open Filter Topology Manifolds

lemma diffProdMap
    {U A : Type} [TopologicalSpace U] [Space U] [Model U A]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [RegularModel U 1]
    {V B : Type} [TopologicalSpace V] [Space V] [Model V B]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [RegularModel V 1]
    {U' A' : Type} [TopologicalSpace U'] [Space U'] [Model U' A']
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [RegularModel U' 1]
    {V' B' : Type} [TopologicalSpace V'] [Space V'] [Model V' B']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] [RegularModel V' 1]
    {f : U → U'} {g : V → V'} {z : U × V}
    (hf : SmoothAt 1 f z.1) (hg : SmoothAt 1 g z.2) :
    diff (Prod.map f g) z =
      (diff f z.1).prodMap (diff g z.2) := by
  change diff (fun p => ((f ∘ Prod.fst) p, (g ∘ Prod.snd) p)) z = _
  rw [diff_prodMk (hf.comp smoothAt_fst) (hg.comp smoothAt_snd), diff_comp hf smoothAt_fst,
      diff_comp hg smoothAt_snd, diff_prod1, diff_prod2]
  rfl

private abbrev ringMap (s : ℝ) : UnitAddCircle := s

private lemma saCoord {n : ℕ∞} (s : ℝ) : SmoothAt n (coord (ringMap s)) (ringMap s) :=
  smoothWithin_coord_circle (by simp)

private lemma germ (s : ℝ) :
    coord (ringMap s) ∘ ringMap =ᶠ[𝓝 s] fun t => t - s := by
  filter_upwards [Metric.ball_mem_nhds s (by norm_num : (0:ℝ) < 1/2)] with t ht
  rw [Function.comp_apply, coord_circle, ringMap, ringMap,
    ← AddCircle.coe_sub, circleLog_coe (by simpa [Metric.mem_ball, Real.dist_eq] using ht)]

private lemma laRing (s : ℝ) : LocalDiffeomorphismAt ⊤ ringMap s := by
  have ha : SmoothAt ⊤ (fun t => t + s) (coord (ringMap s) (ringMap s)) :=
    SmoothAt.of_contDiff (contDiff_id.add contDiff_const)
  refine ⟨fun y => coord (ringMap s) y + s,
    smooth_coe_circle s, ha.comp (saCoord s), ?_, ?_⟩
  · filter_upwards [germ s] with t ht
    rw [Function.comp_apply] at ht
    rw [ht, sub_add_cancel]
  · exact Eventually.of_forall fun y => by simp [coord_circle, ringMap]

private lemma diffRing (s : ℝ) :
    diff ringMap s = ContinuousLinearMap.id ℝ ℝ := by
  have := diff_congr (germ s)
  rw [diff_comp (saCoord s) (smooth_coe_circle s), diff_coord_self, diff_selfModel] at this
  exact this.trans ((hasFDerivAt_id s).sub_const s).fderiv

local notation "P" => ℝ × ℝ

private def negturn (x : P) : P := (-x.1, 1/2 - x.2)

private lemma negturn_add : negturn = fun x => -x + (0, 1/2) := by
  funext x
  ext <;> simp [negturn]; ring

private lemma laNegturn (x : P) : LocalDiffeomorphismAt ⊤ negturn x := by
  have h (x : P) : SmoothAt ⊤ negturn x := by
    rw [negturn_add]
    exact SmoothAt.of_contDiff (contDiff_id.neg.add contDiff_const)
  have k (x : P) : negturn (negturn x) = x := by simp [negturn]
  exact ⟨negturn, h x, h _, Eventually.of_forall k, Eventually.of_forall k⟩

private lemma diffNegturn (x : P) :
    diff negturn x = -ContinuousLinearMap.id ℝ P := by
  rw [negturn_add, diff_selfModel]
  exact ((hasFDerivAt_id x).neg.add_const _).fderiv

private def seamChartCoordinates : Bool → P → ℝ × UnitAddCircle
  | false => Prod.map id ringMap
  | true => (Prod.map id ringMap) ∘ negturn

private lemma toTubeCoordinates_eq (b : Bool) :
    toTubeCoordinates b = Prod.map (seamChartCoordinates b) id := by cases b <;> rfl

private lemma laSeamChartCoordinates (b : Bool) (x : P) : LocalDiffeomorphismAt ⊤
    (seamChartCoordinates b) x := by
  have h (x : P) : LocalDiffeomorphismAt ⊤ (Prod.map id ringMap) x := LocalDiffeomorphismAt.id.prodMap (laRing _)
  cases b
  · exact h x
  · exact (h _).comp (laNegturn x)

private lemma diffSeamChartCoordinates (b : Bool) (x : P) :
    diff (seamChartCoordinates b) x =
      if b then -ContinuousLinearMap.id ℝ P else ContinuousLinearMap.id ℝ P := by
  have h (x : P) : diff (seamChartCoordinates false) x = ContinuousLinearMap.id ℝ P := by
    unfold seamChartCoordinates
    rw [diffProdMap smoothAt_id (smooth_coe_circle _), diffRing, diff_id]
    rfl
  cases b
  · exact h x
  · change diff ((seamChartCoordinates false) ∘ negturn) x = _
    rw [diff_comp ((laSeamChartCoordinates _ _).smoothAt.of_le le_top) ((laNegturn _).smoothAt.of_le le_top),
      h, diffNegturn]
    rfl

lemma laToTubeCoordinates (b : Bool) (x : ChartDomain) : LocalDiffeomorphismAt ⊤
    (toTubeCoordinates b) x := by
  rw [toTubeCoordinates_eq]
  exact (laSeamChartCoordinates _ _).prodMap LocalDiffeomorphismAt.id

lemma diffToTubeCoordinates (b : Bool) (x : ChartDomain) :
    diff (toTubeCoordinates b) x =
      (if b then -ContinuousLinearMap.id ℝ P else ContinuousLinearMap.id ℝ P).prodMap
        (ContinuousLinearMap.id ℝ P) := by
  rw [toTubeCoordinates_eq, diffProdMap ((laSeamChartCoordinates _ _).smoothAt.of_le le_top) smoothAt_id, diffSeamChartCoordinates, diff_id]

lemma toTubeCoordinatesInvertible (b : Bool) (x : ChartDomain) :
    (diff (toTubeCoordinates b) x).IsInvertible := by
  rw [diffToTubeCoordinates]
  cases b
  · exact ⟨ContinuousLinearEquiv.refl ℝ (P × P), rfl⟩
  · exact ⟨(ContinuousLinearEquiv.neg ℝ (M := P)).prodCongr
      (ContinuousLinearEquiv.refl ℝ P), rfl⟩

end Yamabe.Surgery.ArcTorus.TubeCharts

end

end

end OAI
