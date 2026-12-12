module

public import OAI.Analysis.MatrixNorm.BlockDiagonal
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Stack matrix sections

Elementary calculus for the stacked evaluations and jets used in
Cauchy calibration. The analytic lemma `analyticAt_l2` plays for
`Matrix.Norms.L2Operator` the role that
`OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic` plays for the entrywise norm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology

variable {ι m n p : Type*}

/-- Stack rows of matrices vertically, putting mode index first. -/
def rows (f : ι → Matrix m n ℂ) : Matrix (ι × m) n ℂ :=
  Matrix.of fun a b => f a.1 a.2 b

lemma rows_apply (f : ι → Matrix m n ℂ) (a b) : rows f a b = f a.1 a.2 b := rfl

/-- Stacked Taylor coefficients at zero. -/
def jet (d : ℕ) (f : ℂ → Matrix m n ℂ) : Matrix (Fin d × m) n ℂ :=
  Matrix.of fun a b => PowerSeries.coeff a.1.val (taylorSeries 0 (fun z => f z a.2 b))

lemma jet_apply (d : ℕ) (f : ℂ → Matrix m n ℂ) (a b) :
    jet d f a b = PowerSeries.coeff a.1.val (taylorSeries 0 (fun z => f z a.2 b)) := rfl

lemma rows_add (f g : ι → Matrix m n ℂ) :
    rows (fun i => f i + g i) = rows f + rows g := rfl

lemma rows_sub (f g : ι → Matrix m n ℂ) :
    rows (fun i => f i - g i) = rows f - rows g := rfl

lemma rows_smul (f : ι → Matrix m n ℂ) (c : ℂ) :
    rows (fun i => c • f i) = c • rows f := rfl

lemma rows_mul [Fintype n] (f : ι → Matrix m n ℂ) (g : Matrix n p ℂ) :
    rows f * g = rows (fun i => f i * g) := rfl

variable [Fintype ι] [Fintype m]

lemma cross_rows [DecidableEq ι] (A : ι → Matrix p m ℂ) (f : ι → Matrix m n ℂ) :
    rowBlockDiagonal A * rows f = rows (fun i => A i * f i) := by
  ext ⟨i, a⟩ b
  simp only [mul_apply, Fintype.sum_prod_type, rowBlockDiagonal_apply, rows_apply, ite_mul,
    zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma kron_rows [DecidableEq m] (A : Matrix p ι ℂ) (f : ι → Matrix m n ℂ) :
    (A ⊗ₖ 1) * rows f = rows (fun i => ∑ j, A i j • f j) := by
  ext ⟨i, a⟩ b
  simp [mul_apply, Fintype.sum_prod_type, rows_apply, one_apply, mul_ite, ite_mul,
    Matrix.sum_apply]

lemma diag_rows [DecidableEq ι] [DecidableEq m] (c : ι → ℂ) (f : ι → Matrix m n ℂ) :
    (diagonal c ⊗ₖ 1) * rows f = rows (fun i => c i • f i) := by
  simp [kron_rows, diagonal_apply, ite_smul]

variable [Fintype n] [DecidableEq n]

lemma norm_rows {f : ι → Matrix m n ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖f i‖ ≤ B) :
    ‖rows f‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  rw [l2_opNorm_le_iff_sq (by positivity)]
  intro x
  rw [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  calc
    _ ≤ ∑ _ : ι, (B ^ 2 * ∑ j, ‖x j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => (l2_opNorm_le_iff_sq hB).mp (h i) x
    _ = _ := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma analyticAt_l2 {f : E → Matrix m n ℂ} {x : E} :
    AnalyticAt ℂ f x ↔ ∀ a b, AnalyticAt ℂ (fun z => f z a b) x := by
  let e : (m → n → ℂ) ≃L[ℂ] Matrix m n ℂ :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  refine Iff.trans (b := AnalyticAt ℂ (e.symm ∘ f) x) ?_ ?_
  · exact ⟨fun h => (e.symm.analyticAt _).comp h, fun h => (e.analyticAt _).comp h⟩

  · exact (analyticAt_pi_iff (f := fun a z b => f z a b)).trans
      (forall_congr' fun a => analyticAt_pi_iff (f := fun b z => f z a b))

lemma analyticOnNhd_l2 {f : E → Matrix m n ℂ} {s : Set E} :
    AnalyticOnNhd ℂ f s ↔ ∀ a b, AnalyticOnNhd ℂ (fun z => f z a b) s := by
  constructor
  · exact fun h a b _ hx => analyticAt_l2.mp (h _ hx) a b
  · exact fun h _ hx => analyticAt_l2.mpr fun a b => h a b _ hx

lemma analytic_rows {f : ι → E → Matrix m n ℂ} {s : Set E} (h : ∀ i, AnalyticOnNhd ℂ (f i) s) :
    AnalyticOnNhd ℂ (fun z => rows (fun i => f i z)) s :=
  analyticOnNhd_l2.mpr fun a b => analyticOnNhd_l2.mp (h a.1) a.2 b

open PowerSeries

section Strip

/-- Divide out a power of `z`, assuming enough vanishing. -/
def strip (d : ℕ) (f : ℂ → Matrix m n ℂ) (z : ℂ) : Matrix m n ℂ :=
  if z = 0 then Matrix.of fun a b => coeff d (taylorSeries 0 (fun t => f t a b))
  else (z ^ d)⁻¹ • f z

omit [Fintype m] [Fintype n] [DecidableEq n] in
lemma strip_ne {z : ℂ} (hz : z ≠ 0) (d : ℕ) (f : ℂ → Matrix m n ℂ) :
    strip d f z = (z ^ d)⁻¹ • f z := ite_eq_right hz

omit [Fintype m] [Fintype n] [DecidableEq n] in
lemma strip_zero (d : ℕ) (f : ℂ → Matrix m n ℂ) (a b) :
    strip d f 0 a b = coeff d (taylorSeries 0 (fun t => f t a b)) := by
  simp [strip]

lemma analytic_strip {s : Set ℂ} {f : ℂ → Matrix m n ℂ} (hf : AnalyticOnNhd ℂ f s) (d : ℕ)
    (h : ∀ a b (k : ℕ), k < d → coeff k (taylorSeries 0 (fun t => f t a b)) = 0) :
    AnalyticOnNhd ℂ (strip d f) s := by
  intro z hz
  rcases ne_or_eq z 0 with hz' | rfl
  · exact (((analyticAt_id.pow d).inv (pow_ne_zero _ hz')).smul (hf z hz)).congr
      ((eventually_ne_nhds hz').mono fun _ hw => (strip_ne hw _ _).symm)
  refine analyticAt_l2.mpr fun a b => ?_
  have ha := analyticAt_l2.mp (hf _ hz) a b
  obtain ⟨g, hag, he⟩ := (natCast_le_analyticOrderAt ha).mp
    ((natCast_le_analyticOrderAt_iff_coeff_taylorSeries ha d).mpr (h a b))
  simp only [sub_zero, smul_eq_mul] at he
  refine hag.congr ?_
  filter_upwards [he] with w hw
  rcases ne_or_eq w 0 with hw' | rfl
  · rw [strip_ne hw', Matrix.smul_apply, smul_eq_mul, hw, inv_mul_cancel_left₀ (pow_ne_zero _ hw')]
  · rw [strip_zero, taylorSeries_congr he,
      taylorSeries_fun_mul (show AnalyticAt ℂ (fun z : ℂ => z ^ d) 0 from analyticAt_id.pow d) hag,
      taylorSeries_fun_pow (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id),
      show taylorSeries 0 (fun z => z) = _ from taylorSeries_id 0, map_zero, add_zero]
    simpa [coeff_zero_eq_constantCoeff] using (coeff_X_pow_mul (taylorSeries 0 g) d 0).symm

end Strip

section Sift

/-!
## Sifting the evaluations

Mix samples at points `w zᵢ`, with an array of scalar weights.
Dividing out powers rowwise (and patching at zero), using moments.
-/

lemma coeff_taylor_scale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (k : ℕ) :
    coeff k (taylorSeries 0 (fun w => f (w * c))) = c ^ k * coeff k (taylorSeries 0 f) := by
  refine coeff_taylorSeries_of_eventually_hasSum
    (a := fun k => c ^ k * coeff k (taylorSeries 0 f)) ?_ k
  have ht : Tendsto (fun w => w * c) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝 0) (𝓝 (0 : ℂ)) from tendsto_id).mul_const c
  filter_upwards [ht.eventually (eventually_hasSum_taylorSeries hf)] with w h
  simpa only [sub_zero, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

/-- Mix radial samples. -/
def mix (f : ℂ → Matrix m n ℂ) (z c : ι → ℂ) (w : ℂ) : Matrix m n ℂ :=
  ∑ j, c j • f (w * z j)

lemma coeff_mix {f : ℂ → Matrix m n ℂ} (hf : AnalyticAt ℂ f 0)
    (z c : ι → ℂ) (a b) (k : ℕ) :
    coeff k (taylorSeries 0 (fun w => mix f z c w a b)) =
      (∑ j, c j * z j ^ k) * coeff k (taylorSeries 0 (fun w => f w a b)) := by
  have ha := analyticAt_l2.mp hf a b
  simp only [mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [taylorSeries_fun_sum, map_sum, Finset.sum_mul]
  · simp only [taylorSeries_const_mul, coeff_C_mul, coeff_taylor_scale ha, mul_assoc]
  · intro j _
    have haj : AnalyticAt ℂ (fun w => f w a b) (0 * z j) := by simpa
    exact analyticAt_const.mul (haj.comp (f := fun w => w * z j) (analyticAt_id.mul analyticAt_const))

lemma norm_rad {R : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ 1) : ‖w * z‖ ≤ R := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hz

/-- Holomorphic calibration disk, given suitable vanishing moments. -/
def sift (f : ℂ → Matrix m n ℂ) (z : ι → ℂ) (U : Matrix p ι ℂ)
    (ord : p → ℕ) (w : ℂ) : Matrix (p × m) n ℂ :=
  rows fun i => strip (ord i) (mix f z (U i)) w

variable {R : ℝ} {f : ℂ → Matrix m n ℂ}

/-- Value at zero in terms of the first non-discarded coefficient. -/
lemma sift_zero (hf : AnalyticAt ℂ f 0) (z : ι → ℂ) (U : Matrix p ι ℂ)
    (ord : p → ℕ) (i a b) :
    sift f z U ord 0 (i,a) b =
      (∑ j, U i j * z j ^ ord i) * coeff (ord i) (taylorSeries 0 (fun w => f w a b)) := by
  simp only [sift, rows_apply, strip_zero, coeff_mix hf]

variable [Fintype p]

lemma analytic_sift (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {z : ι → ℂ} (hz : ∀ j, ‖z j‖ ≤ R) {U : Matrix p ι ℂ} {ord : p → ℕ}
    (h : ∀ i (k : ℕ), k < ord i → (∑ j, U i j * z j ^ k) = 0) :
    AnalyticOnNhd ℂ (sift f z U ord) (closedBall 0 1) := by
  apply analytic_rows
  intro i
  apply analytic_strip
  · apply Finset.analyticOnNhd_fun_sum
    intro j _
    exact analyticOnNhd_const.smul
      (hf.comp (f := fun w => w * z j) (analyticOnNhd_id.mul analyticOnNhd_const)
        (fun w hw => mem_closedBall_zero_iff.mpr
         (norm_rad (hz j) (mem_closedBall_zero_iff.mp hw))))
  intro a b k hk
  rw [coeff_mix (hf 0 (mem_closedBall_self hR)), h _ _ hk, zero_mul]

variable [DecidableEq p] [DecidableEq m]

omit [Fintype n] [DecidableEq n] in
lemma sift_ne {w : ℂ} (hw : w ≠ 0) (z : ι → ℂ) (U : Matrix p ι ℂ) (ord : p → ℕ) :
    sift f z U ord w =
      (diagonal (fun i => (w ^ ord i)⁻¹) ⊗ₖ (1 : Matrix m m ℂ)) *
        ((U ⊗ₖ (1 : Matrix m m ℂ)) * rows (fun j => f (w * z j))) := by
  simp only [sift, strip_ne hw, mix]
  rw [kron_rows, diag_rows]

end Sift

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
