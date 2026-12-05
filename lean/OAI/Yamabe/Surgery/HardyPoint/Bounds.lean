module
public import OAI.Yamabe.Surgery.Klein.Basic
import Mathlib.Tactic.LinearCombination
public import OAI.Yamabe.Surgery.HardyBlockMetric
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.Pants.Geometry
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-! Bounds for transferring the Hardy estimate to product coordinates. -/

public section
namespace Yamabe.Surgery.HardyPoint
open Klein

private theorem C_le : C ≤ 4 := by
  have : Real.arsinh (1 / Real.sqrt 2) ≤ 1 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    refine le_trans ?_ (Real.self_le_sinh_iff.mpr (by norm_num : (0:ℝ) ≤ 1))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  unfold C
  linarith

theorem tf_bound {x : ℝ × ℝ} (hx : x ∈ hex) (i : Fin 3) :
    (toCuff i x).1 ∈ Set.Icc (0:ℝ) 16 := by
  have h₁ (j) := (abs_le.mp (hx j)).1
  have h₂ (j) := (abs_le.mp (hx j)).2
  have hd : dot x x ≤ 2/3 := by
    have hp : 0 ≤ (1 + q 0 x)*(1 + q 1 x)*(1 + q 2 x) := by
      exact mul_nonneg (mul_nonneg (by linarith [h₁ 0]) (by linarith [h₁ 1])) (by linarith [h₁ 2])
    have hn : 0 ≤ (1 - q 0 x)*(1 - q 1 x)*(1 - q 2 x) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (h₂ 0)) (sub_nonneg.mpr (h₂ 1)))
        (sub_nonneg.mpr (h₂ 2))
    simp +decide [q] at hp hn
    unfold dot
    linear_combination hp / 3 + hn / 3
  have hd' : 0 < 1 - dot x x := by linarith
  have ht : T x ≤ 2 := by
    rw [T, div_le_iff₀ (Real.sqrt_pos_of_pos hd')]
    nlinarith [Real.sq_sqrt hd'.le, Real.sqrt_nonneg (1 - dot x x)]
  have ht₀ : 0 ≤ T x := by unfold T; positivity
  constructor
  · exact mul_nonneg C_pos.le (mul_nonneg ht₀ (sub_nonneg.mpr (h₂ i)))
  · calc
      (toCuff i x).1 = C * (T x * (1 - q i x)) := rfl
      _ ≤ 4 * (2 * 2) := by
        exact mul_le_mul C_le
          (mul_le_mul ht (by linarith [h₁ i]) (sub_nonneg.mpr (h₂ i)) (by norm_num))
          (mul_nonneg ht₀ (sub_nonneg.mpr (h₂ i))) (by norm_num)
      _ = 16 := by norm_num

theorem norm_bound {p : ℝ} (hp : |p| < width) (v : ℝ × ℝ) :
    ‖v‖^2 ≤ 1000 * (v.1*v.1/(p^2+C^2) + (p^2+C^2)*v.2*v.2) := by
  have ha : 1 ≤ p^2+C^2 := by nlinarith [C_gt]
  have hb : p^2+C^2 ≤ 1000 := by
    rw [width, abs_lt] at hp
    nlinarith [C_gt, C_le]
  have hv : 0 ≤ (p^2+C^2)*v.2*v.2 := by rw [mul_assoc, ← sq]; positivity
  have hw : 0 ≤ v.1*v.1/(p^2+C^2) := by rw [← sq]; positivity
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |v.1| |v.2| with h|h
  · rw [max_eq_right h, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg v.2)]
  · rw [max_eq_left h, sq_abs]
    have := mul_le_mul_of_nonneg_left hb hw
    rw [div_mul_cancel₀ _ (by linarith : p^2+C^2 ≠ 0)] at this
    linarith

end Yamabe.Surgery.HardyPoint

end
end OAI

namespace OAI

/-!
# Hardy bound: transferring from product/collar coordinates

For each factor we want a crude upper bound on that summand of the metric
(times depth squared). The reference is the fixed pants metric.

* For factors with a bound by the fixed metric already, just lose a
  global constant (bounded depth).
* In a cuff collar at momentum p, it suffices to have a bound of order 1/p²
  in the standard coordinates: the fixed metric is uniformly nondegenerate
  in this frame. The conclusion includes p = 0 with no need for a bound there.
* Combine these observations in product coordinates, cuff coordinates on one
  factor only, or cuff coordinates on both factors.
-/

namespace Yamabe.Surgery.HardyPoint

open Manifolds BlockPoint
open Klein (width)
local notation "V" => ℝ × ℝ
local notation "G" => Gram ((ℝ × ℝ) × (ℝ × ℝ))

private theorem depth_sq {x : Pants} (hx : x ∈ Pants.core) :
    x.boundary^2 ≤ 1000 := by
  have h : x.boundary ≤ 16 :=
    (Finset.inf'_le (fun i => Pants.depth i x) (Finset.mem_univ 0)).trans
      (tf_bound hx 0).2
  exact (pow_le_pow_left₀ ((Pants.core_boundary x).mp hx) h 2).trans (by norm_num)

open Filter Topology in
private theorem depth_bound {C : ℝ} (hC : 0 ≤ C)
    {x : Pants} (hx : x ∈ Pants.core) {v : V} {a : ℝ}
    (ha : a ≤ C * Pants.metric x v v) :
    x.boundary^2 * a ≤ (1000 * C) * Pants.metric x v v := by
  have hg : IsGram (Pants.metric x) :=
    (Pants.metric_good x).2.self_of_nhdsWithin (Set.mem_insert ..)
  have hm : 0 ≤ Pants.metric x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hg.pos hv).le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (depth_sq hx) (mul_nonneg hC hm))

private theorem pull_val (g : G) (L) (x y : (ℝ×ℝ) × (ℝ×ℝ)) :
    g.pull L x y = g (L x) (L y) := rfl

/-- The cuff metric is bounded below by 1/1000 times the coordinate norm square.
Transfer a normal-direction estimate to all vectors on the cuff side. -/
private theorem cuff_bound {C : ℝ} (hC : 0 ≤ C)
    (i : Fin 3) {x : ℝ × UnitAddCircle} (hx : |x.1| < width)
    (cost : (ℝ × ℝ) → ℝ)
    (hn : ∀ w, x.1^2 * cost (diff (Pants.cuff i) x w) ≤ C * ‖w‖^2)
    (v : V) :
    (Pants.cuff i x).boundary ^ 2 * cost v ≤
      (1000 * C) * Pants.metric (Pants.cuff i x) v v := by
  obtain ⟨w, rfl⟩ :=
    ((Pants.cuff_invLocalDiffeomorphismAt i hx).of_le le_top).diff_bijective.2 v
  rw [Pants.boundary_cuff i hx, Pants.metric_cuff i hx]
  exact (hn w).trans ((mul_le_mul_of_nonneg_left (norm_bound hx w) hC).trans
    (le_of_eq (by ring)))

public theorem of_diag {C : ℝ} (hC : 0 ≤ C)
    {z : BlockPoint} (hz : z ∈ core) {g : G}
    (h₁ : ∀ v : V, g (v, 0) (v, 0) ≤ C * Pants.metric z.coordinates.1 v v)
    (h₂ : ∀ v : V, g (0, v) (0, v) ≤ C * Pants.metric z.coordinates.2 v v) :
    HardyPoint (1000*C) z g := by
  exact ⟨fun _ => depth_bound hC (mem_core.mp hz).1 (h₁ _),
    fun _ => depth_bound hC (mem_core.mp hz).2 (h₂ _)⟩

public theorem via_firstMap {C : ℝ} (hC : 0 ≤ C)
    {e : Seam} {x : CollarProduct} (hp : |x.1.1| < width) (hx : x.2 ∈ Pants.core)
    {g h : G} (he : g.pull (diff (firstMap e) x) = h)
    (hn : ∀ v : V, x.1.1^2 * h (v, 0) (v, 0) ≤ C * ‖v‖^2)
    (ht : ∀ v : V, h (0, v) (0, v) ≤ C * Pants.metric x.2 v v) :
    HardyPoint (1000*C) (firstMap e x) g := by
  subst h
  constructor
  · apply cuff_bound hC e.cuff hp (fun v => g (v, 0) (v, 0))
    simpa only [pull_val, diff_firstMap _ hp] using hn
  · intro v
    apply depth_bound hC hx
    simpa only [pull_val, diff_firstMap _ hp, map_zero] using ht v

public theorem via_secondMap {C : ℝ} (hC : 0 ≤ C)
    {e : Seam} {x : CollarProduct} (hp : |x.1.1| < width) (hx : x.2 ∈ Pants.core)
    {g h : G} (he : g.pull (diff (secondMap e) x) = h)
    (hn : ∀ v : V, x.1.1^2 * h (v, 0) (v, 0) ≤ C * ‖v‖^2)
    (ht : ∀ v : V, h (0, v) (0, v) ≤ C * Pants.metric x.2 v v) :
    HardyPoint (1000*C) (secondMap e x) g := by
  subst h
  constructor
  · intro v
    apply depth_bound hC hx
    simpa only [pull_val, diff_secondMap _ hp, map_zero] using ht v
  · apply cuff_bound hC e.cuff hp (fun v => g (0, v) (0, v))
    simpa only [pull_val, diff_secondMap _ hp] using hn

public theorem via_sectorMap {C : ℝ} (hC : 0 ≤ C)
    {s : Sector} {x : CornerCoord} (hp : |x.1.1| < width) (hq : |x.2.1| < width)
    {g h : G} (he : g.pull (diff (sectorMap s) x) = h)
    (h₁ : ∀ v : V, x.1.1^2 * h (v, 0) (v, 0) ≤ C * ‖v‖^2)
    (h₂ : ∀ v : V, x.2.1^2 * h (0, v) (0, v) ≤ C * ‖v‖^2) :
    HardyPoint (1000*C) (sectorMap s x) g := by
  subst h
  constructor
  · apply cuff_bound hC s.edge.cuff hp (fun v => g (v, 0) (v, 0))
    simpa only [pull_val, diff_sectorMap _ ⟨hp, hq⟩, map_zero] using h₁
  · apply cuff_bound hC s.cuff hq (fun v => g (0, v) (0, v))
    simpa only [pull_val, diff_sectorMap _ ⟨hp, hq⟩, map_zero] using h₂

end Yamabe.Surgery.HardyPoint

end OAI
