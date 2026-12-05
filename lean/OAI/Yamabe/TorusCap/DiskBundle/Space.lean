module

public import OAI.Yamabe.TorusCap.DiskBundle.Basic
public import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Manifolds.TorusCharts
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

set_option autoImplicit false
noncomputable section
namespace Yamabe.TorusCap
open Manifolds Set Filter
open scoped Topology

namespace Disk

public lemma coord_eq (x : Disk) : coord x = Subtype.val := rfl

public lemma csrc_eq (x : Disk) : chartSource x = univ := by
  apply eq_univ_of_forall
  intro y
  change Model.mark x y = y
  simp [Model.mark]

private lemma cback_cpos (x y : Disk) : chartInverse x (fullChart x y) = y := by
  simp [chartInverse, fullChart, coord_eq, Model.fromCoords, y.2]

private lemma target (x y : Disk) :
    coord x '' (chartSource x ∩ leafSet y) = Metric.closedBall 0 1 := by
  ext z
  rw [Metric.mem_closedBall, dist_zero_right, csrc_eq, coord_eq]
  exact ⟨by rintro ⟨u,-,rfl⟩; exact u.2,
    fun h => ⟨⟨z,h⟩, ⟨trivial, Unparameterized.leaf _ _⟩,rfl⟩⟩

public lemma ctgt_eq (x : Disk) : leafTarget x = Metric.closedBall 0 1 := target x x

public instance {n : ℕ∞} : RegularModel Disk n where
  mem x := by rw [csrc_eq]; trivial
  isOpen x := by rw [csrc_eq]; exact isOpen_univ
  leftInv x := fun y _ => cback_cpos x y
  smoothOn_coord _ := smooth_subtype_val.smoothOn
  smoothOn_chartInverse x := smoothOn_subtype_iff.mpr (smoothOn_snd.congr <| by
    rintro _ ⟨y,-,rfl⟩
    exact congrArg Subtype.val (cback_cpos x y))
  uniqueDiff x y := by
    rw [target]
    apply uniqueDiffOn_convex (convex_closedBall ..)
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  denseInterior x y := by
    rw [target, interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]

public instance : PathConnectedSpace Disk := by
  change PathConnectedSpace {z : ℂ | ‖z‖ ≤ 1}
  rw [← isPathConnected_iff_pathConnectedSpace]
  simpa [Metric.closedBall] using
    (convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩

public lemma inside_iff (x : Disk) : Inside x ↔ ‖x.1‖ < 1 := by
  rw [Inside, ctgt_eq, ← mem_interior_iff_mem_nhds, interior_closedBall _ one_ne_zero,
    coord_eq, Metric.mem_ball, dist_zero_right]

/-! HasBoundaryCharts-space chart via the Cayley involution. -/

private def cay (z : ℂ) := (1-z)/(1+z)

private lemma cay_re {z : ℂ} (hz : 1 + z ≠ 0) :
    0 ≤ (cay z).re ↔ ‖z‖ ≤ 1 := by
  rw [cay, Complex.div_re, ← add_div,
    le_div_iff₀ (Complex.normSq_pos.mpr hz),
    ← sq_le_sq₀ (norm_nonneg z) zero_le_one,
    Complex.sq_norm]
  simp
  rw [Complex.normSq_apply]
  constructor <;> intro h <;> linarith

private lemma cay_ok {z : ℂ} (hz : 1 + z ≠ 0) : 1 + cay z ≠ 0 := by
  rw [show 1 + cay z = 2 / (1 + z) by unfold cay; field_simp; ring]
  exact div_ne_zero (by norm_num) hz

private lemma cay_self {z : ℂ} (hz : 1 + z ≠ 0) : cay (cay z) = z := by
  rw [cay, div_eq_iff (cay_ok hz)]
  unfold cay
  field_simp
  ring

variable {n : ℕ∞}

private lemma cay_loc {z : ℂ} (hz : 1 + z ≠ 0) :
    ∀ᶠ w in 𝓝 z, 1 + w ≠ 0 :=
  (continuousAt_const.add continuousAt_id).eventually_ne hz

private lemma cay_smooth {z : ℂ} (hz : 1 + z ≠ 0) : SmoothAt n cay z := by
  apply SmoothAt.of_contDiffOn (s := {w | 1 + w ≠ 0}) _ (cay_loc hz)
  unfold cay
  simp only [div_eq_mul_inv]
  exact (contDiffOn_const.sub contDiffOn_id).mul
    ((contDiffOn_const.add contDiffOn_id).inv (fun _ h => h))

private lemma cay_iso {z : ℂ} (hz : 1 + z ≠ 0) (hz' : ‖z‖ ≤ 1) :
    LocalInverseWithin n cay cay {w | ‖w‖ ≤ 1} {w | 0 ≤ w.re} z where
  mem := hz'
  smoothWithin := (cay_smooth hz).smoothWithin
  inv_smoothWithin := (cay_smooth (cay_ok hz)).smoothWithin
  maps := by
    filter_upwards [(cay_loc hz).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hw'
    exact (cay_re hw).mpr hw'
  inv_maps := by
    filter_upwards [(cay_loc (cay_ok hz)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hw'
    exact (cay_re (cay_ok hw)).mp (by rw [cay_self hw]; exact hw')
  left := ((cay_loc hz).mono fun _ h => cay_self h).filter_mono nhdsWithin_le_nhds
  right := ((cay_loc (cay_ok hz)).mono fun _ h => cay_self h).filter_mono nhdsWithin_le_nhds

private lemma neg_iso {z : ℂ} (hz : ‖z‖ ≤ 1) :
    LocalInverseWithin n Neg.neg Neg.neg {w | ‖w‖ ≤ 1} {w | ‖w‖ ≤ 1} z := by
  have hs : Smooth n (fun w : ℂ => -w) := smooth_iff.mpr contDiff_id.neg
  refine ⟨hz, hs.smoothWithin, hs.smoothWithin, ?_, ?_, .of_forall neg_neg, .of_forall neg_neg⟩
  all_goals filter_upwards [self_mem_nhdsWithin] with w hw; simpa using hw

public instance : HasBoundaryCharts Disk n where
  chart x := by
    obtain ⟨g,hg⟩ := LocalInverseWithin.exists_subtype_val (n := n) (s := {w : ℂ | ‖w‖ ≤ 1}) (z := x)
    by_cases hx : 1 + x.1 = 0
    · have hx' : 1 + -x.1 ≠ 0 := by
        have : x.1 = -1 := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
        rw [this]; norm_num
      exact ⟨_, _, Complex.reCLM,
        ((cay_iso hx' (by rw [norm_neg]; exact x.2)).comp (neg_iso x.2)).comp hg⟩
    · exact ⟨_, _, Complex.reCLM, (cay_iso hx x.2).comp hg⟩

end Disk
namespace DiskBundle

public lemma inside_iff (x : DiskBundle) : Inside x ↔ radius (val x) < 1 := by
  rw [inside_prod, and_iff_left (Boundaryless.inside x.2), Disk.inside_iff]
  rfl

public instance {n : ℕ∞} : HasBoundaryCharts DiskBundle n where
  chart x := by
    obtain ⟨f,g,L,h⟩ := HasBoundaryCharts.chart (n := n) x.1
    have hi : leafTarget x.2 ∈ 𝓝 (coord x.2 x.2) := Boundaryless.inside x.2
    have h2 : LocalInverseAt n (coord x.2) (inverseCoord x.2) x.2 :=
      ⟨smoothAt_coord_self _, (smoothWithin_inverseCoord _).smoothAt hi,
        by filter_upwards [chartSource_mem x.2] using fun _ hz =>
          inverseCoord_coord hz (Unparameterized.leaf _ _),
        by filter_upwards [hi] using fun _ hz => coord_inverseCoord hz⟩
    have hp := h.prodMap (LocalInverseAt.iff_localInverseWithin.mp h2)
    rw [univ_prod_univ] at hp
    refine ⟨Prod.map f (coord x.2), Prod.map g (inverseCoord x.2),
      L ∘L ContinuousLinearMap.fst .., ?_⟩
    convert! hp using 1
    ext; simp

public section
variable {X : Type*} [TopologicalSpace X] [Space X]
variable {n : ℕ∞} {f : X → DiskBundle} {s : Set X} {x : X}

lemma smoothWithinAt_iff_val : SmoothWithin n f s x ↔ SmoothWithin n (val ∘ f) s x :=
  ⟨fun h => h.fst.subtype_val.prodMk h.snd, fun h => by
    have h1 : SmoothWithin n (fun t => (f t).1) s x := smoothWithin_subtype_iff.mpr h.fst
    exact h1.prodMk h.snd⟩

lemma smoothAt_iff_val : SmoothAt n f x ↔ SmoothAt n (val ∘ f) x := smoothWithinAt_iff_val
lemma smoothOn_iff_val : SmoothOn n f s ↔ SmoothOn n (val ∘ f) s :=
  forall₂_congr fun _ _ => smoothWithinAt_iff_val
lemma smooth_iff_val : Smooth n f ↔ Smooth n (val ∘ f) :=
  forall_congr' fun _ => smoothAt_iff_val

lemma smooth_val : Smooth n val := (smooth_iff_val (f := id)).mp smooth_id

variable {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma diffWithin_val_comp (f : X → DiskBundle) (s) (x) :
    diffWithin (val ∘ f) s x = diffWithin f s x := rfl
lemma diff_val_comp (f : X → DiskBundle) (x) : diff (val ∘ f) x = diff f x := rfl

lemma diff_val (w) : diff val w = .id ℝ (ℂ × ℝ × ℝ) :=
  diff_id (X := DiskBundle) w

lemma smooth_diskCoordinate : Smooth n diskCoordinate := smooth_val.fst
lemma smooth_a : Smooth n firstAngle := smooth_snd.fst
lemma smooth_b : Smooth n secondAngle := smooth_snd.snd

lemma diff_diskCoordinate (w) : diff diskCoordinate w = .fst ℝ ℂ (ℝ × ℝ) := diff_prod1 w

lemma diff_a (w) :
    diff firstAngle w = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℂ (ℝ × ℝ)) := by
  change diff (Prod.fst ∘ Prod.snd) w = _
  rw [diff_comp smoothAt_fst smoothAt_snd, diff_prod1, diff_prod2]

lemma diff_b (w) :
    diff secondAngle w = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℂ (ℝ × ℝ)) := by
  change diff (Prod.snd ∘ Prod.snd) w = _
  rw [diff_comp smoothAt_snd smoothAt_snd, diff_prod2, diff_prod2]

lemma smooth_core : Smooth n core := smooth_const.prodMk smooth_id

lemma diff_core (w) : diff core w = .inr ℝ ℂ (ℝ × ℝ) := by
  rw [← diff_val_comp]
  change diff (fun u => ((0 : ℂ), id u)) w = _
  rw [diff_prodMk smoothAt_const smoothAt_id, diff_const, diff_id]
  rfl

end
end DiskBundle

public lemma CoreTorus.smooth_loopA {n : ℕ∞} : Smooth n CoreTorus.loopA :=
  smooth_coe_circle.prodMk smooth_const
public lemma CoreTorus.smooth_loopB {n : ℕ∞} : Smooth n CoreTorus.loopB :=
  smooth_const.prodMk smooth_coe_circle

end Yamabe.TorusCap

end

end OAI
