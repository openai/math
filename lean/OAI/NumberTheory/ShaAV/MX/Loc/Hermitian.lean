module
public import OAI.NumberTheory.ShaAV.Metric.Size
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.NumberTheory.HeckeWeil.Money

/-!
## Linear forms peaking at individual points

At an archimedean place we may peak at a point of projective space by
pairing with a unit representative. Here we relate the gap off the
peak to the sup-norm chordal function.
-/

public section
noncomputable section
namespace SAV.MX.Loc

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC ComplexConjugate Finset
open scoped InnerProductSpace

variable (X : PV) (e : ℂ ≃+* ℂ)
local notation "w" => World.inf e

private def vec (x : X) : EuclideanSpace ℂ X.ι :=
  WithLp.toLp 2 (fun i => e (X.coord x i))

private def rep (x : X) :=
  ((‖vec X e x‖ : ℂ)⁻¹) • vec X e x

/-- Coefficients of a linear form peaking at x. -/
def peakCoeff (x : X) (i : X.ι) : ℂ :=
  e.symm (conj (rep X e x i))

/-- Linear form on normalized coordinates. -/
@[expose] def peak (x : X) : X → ℂ :=
  ∑ i, peakCoeff X e x i • X.var i

lemma peak_def (x : X) :
    peak X e x = ∑ i, peakCoeff X e x i • X.var i := rfl

private lemma size_le (x : X) : X.size w x ≤ ‖vec X e x‖ :=
  (w).sup_le (norm_nonneg _) fun i => PiLp.norm_apply_le (vec X e x) i

private lemma sq_le (x : X) :
    ‖vec X e x‖ ^ 2 ≤ Fintype.card X.ι * (X.size w x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (X.le_size w x i) _

private lemma pos (x : X) : 0 < ‖vec X e x‖ :=
  (X.size_pos w x).trans_le (size_le ..)

private lemma norm_rep (x : X) : ‖rep X e x‖ = 1 := by
  rw [rep, norm_smul, norm_inv, Complex.norm_real, norm_norm]
  exact inv_mul_cancel₀ (pos X e x).ne'

lemma peakCoeff_le (x : X) (i : X.ι) : (w).v (peakCoeff X e x i) ≤ 1 := by
  rw [World.v_inf, peakCoeff, RingEquiv.apply_symm_apply, Complex.norm_conj]
  exact (PiLp.norm_apply_le _ _).trans (norm_rep ..).le

private lemma peak_eq (x y : X) :
    e (peak X e x y) = ⟪rep X e x, vec X e y⟫_ℂ := by
  simp [peak, peakCoeff, PiLp.inner_apply, vec, mul_comm, PV.var]

private lemma peak_self (x : X) :
    (w).v (peak X e x x) = ‖vec X e x‖ := by
  rw [World.v_inf, peak_eq, rep, inner_smul_left, inner_self_eq_norm_sq_to_K,
    norm_mul, norm_pow]
  simp
  field_simp [(pos X e x).ne']

lemma peak_self_ge (x : X) : X.size w x ≤ (w).v (peak X e x x) :=
  (size_le ..).trans (peak_self ..).ge

lemma peak_ne (x : X) : peak X e x x ≠ 0 :=
  (w).v.pos_iff.mp ((X.size_pos w x).trans_le (peak_self_ge ..))

private lemma wedge_le (x y : X) (a : ℂ) :
    (w).wedge (X.coord x) (X.coord y) ≤ 2 * X.size w x * ‖vec X e y - a • rep X e x‖ := by
  have hx := X.size_pos w x
  apply (w).sup_le (by positivity)
  rintro ⟨i,j⟩
  let z := vec X e y - a • rep X e x
  have h (i j : X.ι) : ‖e (X.coord x i) * z j‖ ≤ X.size w x * ‖z‖ := by
    rw [norm_mul]
    exact mul_le_mul (X.le_size w x i) (PiLp.norm_apply_le _ _) (norm_nonneg _) hx.le
  have heq : e (X.coord x i * X.coord y j - X.coord x j * X.coord y i) =
      e (X.coord x i) * z j - e (X.coord x j) * z i := by
    simp [z, rep, vec]
    ring
  rw [World.v_inf, heq, mul_assoc, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h i j) (h j i))

private lemma resid_sq (x y : X) :
    ‖vec X e y - e (peak X e x y) • rep X e x‖ ^ 2 =
    ‖vec X e y‖ ^ 2 - (w).v (peak X e x y) ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm,
    ← peak_eq, Complex.mul_conj', ← Complex.ofReal_pow,
    norm_smul, norm_rep, World.v_inf]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

lemma peak_decay (x y : X) :
    (w).v (peak X e x y) / (w).v (peak X e y y) ≤
      1 - X.chord w x y ^ 2 / (8 * (Fintype.card X.ι + 1)) := by
  rw [peak_self X e y]
  have hw := wedge_le X e x y (e (peak X e x y))
  have hw0 : 0 ≤ (w).wedge (X.coord x) (X.coord y) := (w).sup_nonneg _
  apply le_sub_comm.mp
  calc
    _ ≤ ‖vec X e y - e (peak X e x y) • rep X e x‖ ^ 2 / (2 * ‖vec X e y‖ ^ 2) := by
      rw [PV.chord]
      money only [hw, hw0, X.size_pos w x, X.size_pos w y, sq_le X e y, pos X e y]
    _ ≤ _ := by
      rw [resid_sq]
      have hp := pos X e y
      field_simp
      linarith [sq_nonneg (‖vec X e y‖ - (w).v (peak X e x y))]

end SAV.MX.Loc
