module

public import OAI.NumberTheory.Langlands.Tensor.Perimeter.Width
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.Tensor.GaussianMore
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Gaussian mean width is half polygon perimeter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Perimeter

open Filter
open scoped Topology

open ProbabilityTheory MeasureTheory
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset E}

variable [Fact (Module.finrank ℝ E = 2)]

theorem twice_meanWidth (hs : s.Nonempty) :
    2 * meanWidth s = ∑ n ∈ edges s, meanWidth (face s n) := by
  classical
  borelize E
  have w (t : Finset E) : width t = suppFun t + suppFun (-t) := by
    ext; simp [width, suppFun_neg]
  have integrable t : Integrable (width t) (stdGaussian E) := by
    rw [w]; exact (integrable_suppFun _).add (integrable_suppFun _)
  have mean t :
      Real.sqrt (2 * Real.pi) * ∫ g, width t g ∂(stdGaussian E) = 2 * meanWidth t := by
    rw [w, integral_add' (integrable_suppFun _) (integrable_suppFun _), mul_add,
      ← meanWidth_eq, ← meanWidth_eq, meanWidth_neg, two_mul]
  have h : Real.sqrt (2 * Real.pi) * ∫ g, 2 * width s g ∂(stdGaussian E) =
      2 * (2 * meanWidth s) := by
    rw [integral_const_mul, mul_left_comm, mean]
  simp_rw [twice_width hs] at h
  rw [integral_finsetSum _ (fun _ _ => integrable _), Finset.mul_sum] at h
  simp_rw [mean] at h
  rw [← Finset.mul_sum] at h
  linarith

theorem meanWidth_face (hs : s.Nonempty) {n : E} (hn : n ≠ 0) :
    meanWidth (face s n) = Metric.diam (exposed (convexHull ℝ (s : Set E)) n) := by
  classical
  obtain ⟨x,-,y,-,e⟩ := face_segment hs hn
  rw [← convexHull_pair] at e
  have eq := suppFun_eq_of_hull (face_nonempty hs n) (Finset.insert_nonempty x {y}) (by
    simpa using e)
  rw [exposed_hull, e, convexHull_diam, Metric.diam_pair, ← meanWidth_pair]
  exact (meanWidth_le (fun _ => by rw [eq])).antisymm (meanWidth_le (fun _ => by rw [eq]))

omit [Fact (Module.finrank ℝ E = 2)] in
/-- Paper 7 planar Gaussian mean width is half the perimeter of the convex hull. -/
theorem meanWidth_eq_half_perimeter (hd : Module.finrank ℝ E = 2) (hs : s.Nonempty) :
    meanWidth s = polygonPerimeter (convexHull ℝ (s : Set E)) / 2 := by
  have := Fact.mk hd
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm, twice_meanWidth hs,
    polygonPerimeter, finsum_mem_eq_finite_toFinset_sum _ (finite_edgeNormals s)]
  exact Finset.sum_congr rfl fun _ hn => meanWidth_face hs (ne_zero (mem_edges.mp hn).1)

end OAI.NumberTheory.Langlands.Tensor.Perimeter
