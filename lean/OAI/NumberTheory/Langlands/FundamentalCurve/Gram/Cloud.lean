module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.API
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# Euclidean clouds for measured Grams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

open scoped Matrix RealInnerProductSpace

variable {d : ℕ} {I : Type} [Fintype I]

private theorem embed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Module.finrank ℝ E ≤ d) :
    ∃ f : E → V d, ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
  let b := (stdOrthonormalBasis ℝ E).repr
  let e := Fin.castLEEmb h
  refine ⟨fun x => WithLp.toLp 2 (pad e (b x).ofLp), fun x y => ?_⟩
  rw [← b.inner_map_map x y]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) ?_
  · rw [pad_zero _ _ _ hi, zero_mul]
  · intro
    rw [pad_apply, pad_apply]

open scoped MatrixOrder in
theorem exists_gram {M : Matrix I I ℝ} (h : M.PosSemidef) (r : M.rank ≤ d) :
    ∃ v : I → V d, Matrix.gram ℝ v = M := by
  classical
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let f := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  let S := (Submodule.span ℝ (range A.col)).map f.toLinearMap
  have hf : Module.finrank ℝ S ≤ d := by
    rw [Matrix.star_eq_conjTranspose, Matrix.rank_conjTranspose_mul_self,
      Matrix.rank_eq_finrank_span_cols] at r
    exact (f.finrank_map_eq _).trans_le r
  let u (i) : S := ⟨f (A.col i), _, Submodule.subset_span (mem_range_self i), rfl⟩
  obtain ⟨g,hg⟩ := embed S hf
  refine ⟨fun i => g (u i), ?_⟩
  ext i j
  rw [Matrix.gram_apply, hg]
  change ⟪(WithLp.toLp 2 (A.col i)), WithLp.toLp 2 (A.col j)⟫ = _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.col_apply, Matrix.mul_apply, Matrix.star_apply]
  simp [mul_comm]

def unit (i : I) : I → ℤ := by
  classical
  exact Pi.single i 1

def mark (v : I → V d) (x : I → ℤ) : V d :=
  ∑ i, (x i : ℝ) • v i

def stamp (v : I → V d) : (I → ℤ) → ℝ :=
  fun x => ‖mark v x‖ ^ 2

@[simp] theorem mark_unit (v : I → V d) (i) : mark v (unit i) = v i := by
  classical
  simp [mark, unit, Pi.single_apply]

theorem mark_pad {J : Type} [Fintype J] (v : J → V d)
    (e : I ↪ J) (x : I → ℤ) :
    mark v (pad e x) = mark (v ∘ e) x := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun i hi => by rw [pad_zero _ _ _ hi]; simp)
    (fun i => by rw [pad_apply]; rfl)

theorem stamp_gram (v : I → V d) (x) :
    stamp v x = value (Matrix.gram ℝ v) x := by
  simpa [stamp, mark, value, real_inner_self_eq_norm_sq] using
    (Matrix.star_dotProduct_gram_mulVec v (fun i => (x i : ℝ)) (fun i => (x i : ℝ))).symm

theorem stamp_rot (v : I → V d) (g : OrthoGroup d) :
    stamp (g ∘ v) = stamp v := by
  funext x
  simp [stamp, mark, ← map_smul, ← map_sum]

theorem stamp_smul (v : I → V d) (r : ℝ) :
    stamp (r • v) = r^2 • stamp v := by
  funext x
  unfold stamp
  have : mark (r • v) x = r • mark v x := by
    simp only [mark, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [this]
  simp [norm_smul, mul_pow]

theorem cross_stamp (v : I → V d) (i j) :
    stamp v (unit i + unit j) - stamp v (unit i) - stamp v (unit j) =
      2 * ⟪v i, v j⟫ := by
  unfold stamp
  have : mark v (unit i + unit j) = mark v (unit i) + mark v (unit j) := by
    simp [mark, add_smul, Finset.sum_add_distrib]
  rw [this, mark_unit, mark_unit, norm_add_sq_real]
  ring

theorem inner_stamp {v w : I → V d} (h : stamp v = stamp w) (i j) :
    ⟪v i, v j⟫ = ⟪w i, w j⟫ := by
  have := cross_stamp v i j
  rw [h, cross_stamp] at this
  exact mul_left_cancel₀ (by norm_num) this.symm

theorem independent_stamp {v w : I → V d} (h : stamp v = stamp w) :
    LinearIndependent ℝ v ↔ LinearIndependent ℝ w := by
  have hg : Matrix.gram ℝ v = Matrix.gram ℝ w := by
    ext i j
    exact inner_stamp h i j
  rw [← Matrix.posDef_gram_iff_linearIndependent, hg,
    Matrix.posDef_gram_iff_linearIndependent]

theorem continuous_stamp :
    Continuous (stamp (I := I) (d := d)) := by
  unfold stamp mark
  fun_prop

variable {A Z : Type} [Nonempty I]

def Data.receipt (D : Data A) (p : I → A) (w : D.W I) : (I → ℤ) → ℝ :=
  fun x => D.fee p x w

variable [One Z] [AddCommGroup A] [Module ℝ A]
  {q : Z → A} {D : Data A}

theorem Laws.exists_cloud (h : Laws q d D) {p : I → A} (hp : Test q p) :
    ∀ᵐ w ∂(D.law I), ∃ v : I → V d, stamp v = D.receipt p w := by
  filter_upwards [(h.fees I).model p hp] with w hw
  obtain ⟨M, hm, hr, hv⟩ := hw
  obtain ⟨v, rfl⟩ := exists_gram hm hr
  refine ⟨v, funext fun x => ?_⟩
  rw [stamp_gram, ← hv]
  rfl

theorem Laws.meas_receipt (h : Laws q d D) {p : I → A} (hp : Test q p) :
    Measurable (D.receipt p) :=
  Measurable.of_eval ((h.fees I).meas p hp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
