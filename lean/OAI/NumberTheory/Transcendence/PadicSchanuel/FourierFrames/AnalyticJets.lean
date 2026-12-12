module

public import OAI.LinearAlgebra.Matrix.Toeplitz
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Cauchy
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Payload
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# Analytic jets of transition matrices

Taylor expansions of an analytic matrix give truncated multiplication operators. The estimates
control determinants and coefficients after rescaling around a center.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet truncatedMul_mul truncatedMul_one
  translateJet_zero det_translateJet det_truncatedMul)

open Matrix PowerSeries Metric
open OAI.NumberTheory.Transcendence.Schanuel Leakage
open Real (exp)
open scoped Matrix.Norms.L2Operator Kronecker

variable {m n p : Type} {H K : ℝ} {D : ℕ}

/-- Taylor matrix at zero. -/
abbrev expansion (f : ℂ → Matrix m n ℂ) : Matrix m n ℂ⟦X⟧ :=
  MumfordTate.L.matSeries 0 f

lemma expansion_constant (f : ℂ → Matrix m n ℂ) :
    (expansion f).map constantCoeff = f 0 :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..

variable [Fintype m]

section
variable [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
variable {f : ℂ → Matrix m n ℂ} {g : ℂ → Matrix n p ℂ}

lemma analytic_mul {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => f z * g z) x :=
  analyticAt_l2.mpr (analyticAt_matrix_mul f g (analyticAt_l2.mp hf) (analyticAt_l2.mp hg))

lemma expansion_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    expansion (fun z => f z * g z) = expansion f * expansion g := by
  refine Matrix.ext fun i j => ?_
  have a := analyticAt_l2.mp hf
  have b := analyticAt_l2.mp hg
  simp only [expansion, MumfordTate.L.matSeries, mul_apply, of_apply]
  rw [taylorSeries_fun_sum (fun k _ => (a i k).fun_mul (b k j))]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_mul (a i k) (b k j)

private lemma jet_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet D (fun z => f z * g z) =
      MumfordTate.L.conv D D (expansion f) * jet D g := by
  change MumfordTate.L.pack _ (expansion _) = _ * MumfordTate.L.pack _ (expansion _)
  rw [expansion_mul hf hg, MumfordTate.L.conv_mul_pack le_rfl]

omit [Fintype p] [DecidableEq p] in
private lemma jet_right (hf : AnalyticAt ℂ f 0) (B : Matrix n p ℂ) :
    jet D (fun z => f z * B) = jet D f * B := by
  ext ⟨k,i⟩ j
  have a := analyticAt_l2.mp hf
  simp only [jet_apply, mul_apply]
  rw [taylorSeries_fun_sum (fun l _ => (a i l).fun_mul analyticAt_const), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [taylorSeries_fun_mul (a i l) analyticAt_const, taylorSeries_const, coeff_mul_C]

lemma jet_dilate [DecidableEq m] (hf : AnalyticAt ℂ f 0)
    {s r : ℂ} (hs : s ≠ 0) (hr : r ≠ 0) :
    (diagonal (fun j : Fin D => (s * r ^ j.val)⁻¹) ⊗ₖ 1) *
      jet D (fun z => s • f (z * r)) = jet D f := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext i k
  rw [diagonal_mul, mul_one, jet_apply, jet_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, taylorSeries_const_mul, coeff_C_mul]
  rw [coeff_taylor_scale (analyticAt_l2.mp hf i.2 k), ← mul_assoc s,
    inv_mul_cancel_left₀ (mul_ne_zero hs (pow_ne_zero _ hr))]

end

variable [DecidableEq m]

/-- IntegerEncodingPolynomial on the powers of the local coordinate. -/
def monomialRow (m : Type) [DecidableEq m] (D : ℕ) (z : ℂ) : ModeRow m D :=
  ribbon m fun j => z ^ j.val

lemma analytic_monomialRow (x : ℂ) : AnalyticAt ℂ (monomialRow m D) x :=
  analyticAt_l2.mpr fun _ j => (analyticAt_id.pow j.1.val).mul analyticAt_const

omit [Fintype m] in
lemma jet_monomialRow_add (b : ℂ) :
    jet D (fun z => monomialRow m D (z+b)) = translateJet m D b := by
  ext ⟨j,k⟩ ⟨i,l⟩
  simp only [jet_apply, monomialRow, ribbon, of_apply, translateJet, kroneckerMap_apply]
  have a : AnalyticAt ℂ (fun z => z+b) 0 := analyticAt_id.add analyticAt_const
  rw [taylorSeries_fun_mul (a.fun_pow i.val) analyticAt_const, taylorSeries_const, coeff_mul_C,
    taylorSeries_fun_pow a, taylorSeries_comp_add_const 0 b (fun z => z),
    taylorSeries_fun_id, zero_add,
    ← Polynomial.coe_X, ← Polynomial.coe_C, ← Polynomial.coe_add, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow, mul_comm _ (Nat.cast _)]
  rfl

omit [Fintype m] in
lemma jet_monomialRow :
    jet D (monomialRow m D) = 1 := by
  simpa using (jet_monomialRow_add (m := m) (D := D) 0)

/-! ### Local analytic frames -/

/-- Local frame and inverse in additive coordinate centered at a base. -/
structure LocalFrame (m : Type) where
  base : ℂ
  fore : ℂ → Matrix m m ℂ
  aft : ℂ → Matrix m m ℂ

/-- The uniform local hypotheses just concern a small neighborhood.
Costs `K` needn't be controlled in the geometry, as long as
they're uniform over a cloud (including gate dimensions and mode count). -/
structure BoundedFrame (H K : ℝ) (x : LocalFrame m) : Prop where
  bound : ‖x.base‖ ≤ exp H
  fore : Meromorphic.Disk 0 H K x.fore
  aft : Meromorphic.Disk 0 H K x.aft
  inv : expansion x.fore * expansion x.aft = 1

section

variable (D)

def localTransport (x y : LocalFrame m) : ModeMat m D :=
  truncatedMul D (expansion y.fore) * translateJet m D (y.base - x.base) * truncatedMul D (expansion x.aft)

/-- The output row. It takes arguments

* w : ℂ = global coordinate minus x.base,
* f : the frame matrix on a branch at w.

Argument order supports analytic substitution.
-/
def row (x : LocalFrame m) (w : ℂ) (f : Matrix m m ℂ) : ModeRow m D :=
  f * monomialRow m D w * truncatedMul D (expansion x.aft)

def localRow (x y : LocalFrame m) (z : ℂ) : ModeRow m D :=
  row D x (z + (y.base - x.base)) (y.fore z)

lemma row_local (x : LocalFrame m) (z : ℂ) :
    row D x z (x.fore z) = localRow D x x z := by
  simp [localRow]

end

variable {x y : LocalFrame m}

lemma BoundedFrame.transport_self (hx : BoundedFrame H K x) : localTransport D x x = 1 := by
  rw [localTransport, sub_self, translateJet_zero, mul_one, ← truncatedMul_mul, hx.inv, truncatedMul_one]

lemma analytic_row {w : ℂ → ℂ} {f : ℂ → Matrix m m ℂ} {z : ℂ}
    (hw : AnalyticAt ℂ w z) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => row D x (w t) (f t)) z :=
  analytic_mul (analytic_mul hf ((analytic_monomialRow _).comp hw)) analyticAt_const

lemma BoundedFrame.analytic_local (hy : BoundedFrame H K y) :
    AnalyticOnNhd ℂ (localRow D x y) (closedBall 0 (exp (-H))) :=
  fun z hz => analytic_row (analyticAt_id.add analyticAt_const) (hy.fore z hz).1

lemma BoundedFrame.jet_local (hy : BoundedFrame H K y) : jet D (localRow D x y) = localTransport D x y := by
  have af := hy.fore.analytic
  have ao : AnalyticAt ℂ (fun z => monomialRow m D (z + (y.base - x.base))) 0 :=
    (analytic_monomialRow _).comp (analyticAt_id.add analyticAt_const)
  unfold localRow row
  rw [jet_right (analytic_mul af ao), jet_mul af ao, jet_monomialRow_add]
  rfl

/-- Analytic numerator after adjusting by a ribbon at the source,
divisible by the Dth power. -/
lemma BoundedFrame.analytic_strip (hx : BoundedFrame H K x) :
    AnalyticOnNhd ℂ (strip D (fun z => localRow D x x z - monomialRow m D z))
      (closedBall 0 (exp (-H))) := by
  have af := hx.analytic_local (D := D) (x := x)
  refine Leakage.analytic_strip (fun z hz => (af z hz).sub (analytic_monomialRow z)) D ?_
  intro i j k hk
  have a := analyticAt_l2.mp (af 0 (mem_closedBall_self (Real.exp_nonneg _))) i j
  have b := analyticAt_l2.mp (analytic_monomialRow 0) i j
  simp only [Pi.sub_apply, Matrix.sub_apply, taylorSeries_fun_sub a b, map_sub]
  change jet D _ (⟨k,hk⟩,i) j - jet D _ (⟨k,hk⟩,i) j = 0
  rw [hx.jet_local, hx.transport_self, jet_monomialRow, sub_self]

/-! ### Bounds -/

private lemma overhead : Real.sqrt (Fintype.card (Fin D)) * exp K ≤ exp (D+K) := by
  rw [Fintype.card_fin, Real.exp_add]
  gcongr
  exact (Real.sqrt_le_left (Real.exp_nonneg _)).mpr (by nlinarith [Real.add_one_le_exp D])

lemma ribbon_exp {c : Fin D → ℂ} (hc : ∀ j, ‖c j‖ ≤ exp K) :
    ‖ribbon m c‖ ≤ exp (D+K) :=
  (norm_ribbon (Real.exp_nonneg _) hc).trans overhead

omit [DecidableEq m] in
private lemma norm_jet [Fintype n] [DecidableEq n] (hH : 0 ≤ H)
    {f : ℂ → Matrix m n ℂ} (hf : Meromorphic.Disk 0 H K f) :
    ‖jet D f‖ ≤ exp (D+(K+D*H)) := by
  have e : jet D f = rows (fun i : Fin D => tcoeff f 0 i.val) :=
    Matrix.ext fun i j => (Meromorphic.tcoeff_apply hf.analytic _ _ _).symm
  rw [e]
  have b (i : Fin D) : ‖tcoeff f 0 i.val‖ ≤ exp (K+D*H) :=
    (hf.cauchy _).trans (by gcongr; exact i.isLt.le)
  exact (norm_rows (Real.exp_nonneg _) b).trans overhead

omit [DecidableEq m] in
lemma mul_exp [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {A : Matrix m n ℂ} {B : Matrix n p ℂ}
    (ha : ‖A‖ ≤ exp H) (hb : ‖B‖ ≤ exp K) :
    ‖A * B‖ ≤ exp (H+K) := by
  rw [Real.exp_add]
  exact (l2_opNorm_mul ..).trans (mul_le_mul ha hb (norm_nonneg _) (Real.exp_nonneg _))

lemma norm_truncatedMul (hH : 0 ≤ H) {f : ℂ → Matrix m m ℂ} (hf : Meromorphic.Disk 0 H K f) :
    ‖truncatedMul D (expansion f)‖ ≤ exp (D+(K+D+D*H)) := by
  have hj := jet_mul (D := D) hf.analytic (analytic_monomialRow (D := D) 0)
  rw [jet_monomialRow, mul_one] at hj
  rw [truncatedMul, ← hj]
  apply norm_jet hH
  intro z hz
  refine ⟨analytic_mul (hf z hz).1 (analytic_monomialRow _), mul_exp (hf z hz).2 ?_⟩
  rw [← add_zero (D : ℝ)]
  apply ribbon_exp
  intro j
  rw [norm_pow, Real.exp_zero]
  exact pow_le_one₀ (norm_nonneg _) ((mem_closedBall_zero_iff.mp hz).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH)))

/-! ### Determinant -/

private lemma BoundedFrame.inv_center (hx : BoundedFrame H K x) : x.fore 0 * x.aft 0 = 1 := by
  rw [← expansion_constant x.fore, ← expansion_constant x.aft, ← Matrix.map_mul, hx.inv]
  exact Matrix.map_one _ (map_zero constantCoeff) (map_one constantCoeff)

open Spectrum in
private lemma det_exp {A B : Matrix m m ℂ}
    (ha : ‖A‖ ≤ exp K) (hb : ‖B‖ ≤ exp K) (e : A * B = 1) :
    |Real.log ‖A.det‖| ≤ Fintype.card m * K := by
  let s := LogSVD.choose _ (mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, e⟩)
  rw [← depth_square, s.depth_eq]
  calc
    _ ≤ ∑ j, |s.pitch j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : m, K := Finset.sum_le_sum fun _ _ => s.abs_pitch_le ha e hb _
    _ = _ := by simp

/-- The determinant cost normalized per mode and per register
is bounded independently of both dimensions. -/
lemma det_bound (hx : BoundedFrame H K x) (hy : BoundedFrame H K y) :
    |Real.log ‖(localTransport D x y).det‖| ≤ Fintype.card (Fin D × m) * (K+K) := by
  rw [localTransport, det_mul, det_mul, det_translateJet, mul_one, det_truncatedMul, det_truncatedMul, expansion_constant,
    expansion_constant, ← mul_pow, ← det_mul, norm_pow, Real.log_pow,
    abs_mul, Nat.abs_cast, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hb : dist (0 : ℂ) 0 ≤ exp (-H) := mem_closedBall_self (Real.exp_nonneg _)
  apply det_exp (mul_exp (hy.fore _ hb).2 (hx.aft _ hb).2)
    (mul_exp (hx.fore _ hb).2 (hy.aft _ hb).2)
  rw [← mul_assoc, mul_assoc _ (x.aft 0), (mul_eq_one_comm.mp hx.inv_center), mul_one,
    hy.inv_center]

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets
