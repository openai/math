module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Logarithms of the sheet factors

Each sheet factor has a designated zero modulo the register level. Its
normalized principal logarithm on the upper half-plane determines the
standard branch. Continued values record the sheet shifts along disks, and
logarithmic tubes describe variation near the endpoint markings.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open PolyAction
local notation "τ" => tatePeriod
variable {N : ℕ} {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma spin_primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (spin (1/N)) N := by
  rw [spin, tatePeriod, ← mul_div_assoc, mul_one]
  exact Complex.isPrimitiveRoot_exp _ (NeZero.ne _)

lemma spin_deriv (z : ℂ) : HasDerivAt spin (τ * spin z) z := by
  rw [mul_comm]
  simpa [spin] using! ((hasDerivAt_id' z).const_mul τ).cexp

lemma spin_ana (z : ℂ) : AnalyticAt ℂ spin z := by unfold spin; fun_prop

@[fun_prop] lemma spin_ana_comp {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t => spin (f t)) x := (spin_ana _).comp h

lemma norm_spin (z : ℂ) : ‖spin z‖ = Real.exp (-(2 * Real.pi) * z.im) := by
  simp [spin, Complex.norm_exp, tatePeriod]

lemma norm_spin_lt_one {z : ℂ} : ‖spin z‖ < 1 ↔ 0 < z.im := by
  rw [norm_spin, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
  exact mul_pos_iff_of_pos_left Real.two_pi_pos

lemma spin_div_pow [NeZero N] (z : ℂ) : spin (z/N) ^ N = spin z := by
  rw [← spin_nat, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne N)]

lemma spin_div_int [NeZero N] (k : ℤ) :
    spin ((k:ℂ)/N) = spin (1/N) ^ (k : ZMod N).val := by
  obtain ⟨d,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - (k : ZMod N).val) N).mp
    (by simp)
  have hd' : (k:ℂ) - (k : ZMod N).val = (N:ℂ) * d := by exact_mod_cast hd
  rw [← spin_nat, spin_eq]
  refine ⟨d, ?_⟩
  rw [← mul_div_assoc, mul_one, div_eq_iff (by exact_mod_cast NeZero.ne N), add_mul,
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N)]
  linear_combination hd'

lemma spin_div_add_int [NeZero N] (w : ℂ) (k : ℤ) :
    spin ((w+k)/N) = spin (1/N) ^ (k : ZMod N).val * spin (w/N) := by
  rw [add_comm, add_div, spin_add, spin_div_int]

/-- Sheet factor of one minus the exponential. -/
def sheetFactor (w : ℂ) (b : ZMod N) := 1 - spin ((w - b.val)/N)

/-- Principal value of the normalized log of the sheet factor. -/
def principalSheetLog (w : ℂ) (b : ZMod N) := Complex.log (sheetFactor w b) / τ

lemma sheetFactor_ana (w : ℂ) (b : ZMod N) : AnalyticAt ℂ (sheetFactor · b) w := by
  unfold sheetFactor; fun_prop

section
variable [NeZero N]

lemma sheetFactor_eq (w : ℂ) (b : ZMod N) :
    sheetFactor w b = 1 - spin (1/N) ^ (-b).val * spin (w/N) := by
  simpa [sheetFactor, sub_eq_add_neg] using
    (spin_div_add_int (N := N) w (-(b.val : ℤ)))

lemma sheetFactor_add_int (w : ℂ) (k : ℤ) (b : ZMod N) :
    sheetFactor (w+k) b = sheetFactor w (b-(k : ZMod N)) := by
  rw [sheetFactor, sheetFactor_eq]
  simpa [add_sub_assoc, neg_sub] using
    (spin_div_add_int (N := N) w (k - b.val))

lemma principalSheetLog_add_int (w : ℂ) (k : ℤ) (b : ZMod N) :
    principalSheetLog (w+k) b = principalSheetLog w (b-(k : ZMod N)) := by
  rw [principalSheetLog, sheetFactor_add_int]; rfl

lemma sheetFactor_cast (w : ℂ) (k : ℤ) :
    sheetFactor w (k : ZMod N) = 1 - spin ((w-k)/N) := by
  conv_lhs =>
    rw [show (k : ZMod N) = (0 : ZMod N) - ↑(-k) by simp,
      ← sheetFactor_add_int]
  simp [sheetFactor, sub_eq_add_neg]

lemma sheetFactor_dot (a : Q →₀ ℕ) (x : Q → ℂ) (b : ZMod N) :
    sheetFactor (dot a x) b =
      1 - spin (1/N) ^ (-b).val * monoEval a (fun j => spin (x j/N)) := by
  rw [sheetFactor_eq, div_eq_inv_mul (dot a x), ← dot_smul, spin_dot]
  simp [Function.comp_def, div_eq_inv_mul]

lemma sheetFactor_slit {w : ℂ} (hw : ‖spin w‖ < 1) (b : ZMod N) :
    sheetFactor w b ∈ Complex.slitPlane := by
  rw [sheetFactor, sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg, norm_spin_lt_one]
  simpa only [Complex.div_natCast_im, Complex.sub_im, Complex.natCast_im, sub_zero] using
    div_pos (norm_spin_lt_one.mp hw) (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N)

lemma principalSheetLog_ana {w : ℂ} (hw : ‖spin w‖ < 1) (b : ZMod N) :
    AnalyticAt ℂ (principalSheetLog · b) w :=
  ((sheetFactor_ana w b).clog (sheetFactor_slit hw b)).div_const

lemma spin_principalSheetLog {w : ℂ} (hw : ‖spin w‖ < 1) (b : ZMod N) :
    spin (principalSheetLog w b) = sheetFactor w b :=
  spin_log (Complex.slitPlane_ne_zero (sheetFactor_slit hw b))

end

@[fun_prop] lemma dot_ana [Fintype Q] (a : Q →₀ ℕ)
    {f : E → Q → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t => dot a (f t)) x := by
  simp_rw [dot_sum]
  have h' : ∀ j, AnalyticAt ℂ (fun t => f t j) x := analyticAt_pi_iff.mp h
  fun_prop

variable [DecidableEq Q]

/-- Local logarithms near an endpoint, with one moving coordinate. -/
def coordinateLog (i : Q) (x : Q → ℂ) (z : ℂ) :=
  x + Pi.single i (Complex.log (z / spin (x i)) / τ)

@[simp] lemma coordinateLog_center (i : Q) (x : Q → ℂ) :
    coordinateLog i x (spin (x i)) = x := by simp [coordinateLog]

lemma coordinateLog_still {i j : Q} (hne : j ≠ i) (x : Q → ℂ) (z : ℂ) :
    coordinateLog i x z j = x j := by simp [coordinateLog, hne]

lemma spin_coordinateLog (i : Q) (x : Q → ℂ) {z : ℂ} (hz : z ≠ 0) :
    spin (coordinateLog i x z i) = z := by
  rw [coordinateLog, Pi.add_apply, Pi.single_eq_same, spin_add,
    spin_log (div_ne_zero hz (spin_ne _)), mul_div_cancel₀ _ (spin_ne _)]

lemma ratio_slit {z w : ℂ} (h : dist z (spin w) < ‖spin w‖) :
    z / spin w ∈ Complex.slitPlane := by
  have : ‖(z - spin w) / spin w‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (spin_ne _)), ← dist_eq_norm]
    exact h
  simpa [sub_div] using Complex.mem_slitPlane_of_norm_lt_one this

lemma coordinateLog_comp_ana [Fintype Q] (i : Q)
    {f : E → Q → ℂ} {g : E → ℂ} {x}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : dist (g x) (spin (f x i)) < ‖spin (f x i)‖) :
    AnalyticAt ℂ (fun t => coordinateLog i (f t) (g t)) x := by
  have hi : AnalyticAt ℂ (fun t => f t i) x := analyticAt_pi_iff.mp hf i
  have ha := ((hg.div (spin_ana_comp hi) (spin_ne _)).clog (ratio_slit h)).div_const
    (c := τ)
  exact hf.add (((ContinuousLinearMap.single ℂ (fun _ => ℂ) i).analyticAt _).comp ha)

lemma coordinateLog_ana [Fintype Q] {i : Q} {x : Q → ℂ} {z}
    (h : dist z (spin (x i)) < ‖spin (x i)‖) :
    AnalyticAt ℂ (coordinateLog i x) z :=
  coordinateLog_comp_ana i analyticAt_const analyticAt_id h

lemma principalSheetLog_dot_add_single [NeZero N] [Fintype Q] (a : Q →₀ ℕ)
    (x : Q → ℂ) (i : Q) (k : ℤ) (b : ZMod N) :
    principalSheetLog (dot a (x + Pi.single i (k : ℂ))) b =
      principalSheetLog (dot a x) (b - (a i : ZMod N) * (k : ZMod N)) := by
  rw [dot_add, dot_single]
  simpa only [Int.cast_mul, Int.cast_natCast] using principalSheetLog_add_int (dot a x) (a i * k) b

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
