module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.FogIntegral
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.PrimeMeasure
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.NumberTheory.Langlands.ArchMeasure

/-!
# The beta strip in the finite omission case
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open MeasureTheory Set Function Filter Topology
open Complex
open scoped Classical Real ENNReal NNReal ContDiff ComplexConjugate

namespace Optics

open ArithmeticIntersections

variable {S : Set Nat.Primes}

lemma beta_x (hs : S.Finite) {r : ℝ} (hr : r < 1/2) :
    Integrable (fun x => x * Real.exp (r*x)) (betaMeasure S) := by
  rw [betaMeasure,integrable_add_measure, integrable_archMeasure_iff,
    integrable_primeMeasure_iff]
  constructor
  · have h := integrable_archMeasure_iff.mp (integrable_arch_id (sub_pos.mpr hr))
    have e (x) : archDensity (1/2-r) x • x =
        archDensity (1/2) x • (x * Real.exp (r*x)) := by
      simp only [archDensity,smul_eq_mul,
        show -(1/2-r)*x = -(1/2)*x + r*x by ring,Real.exp_add]
      ring
    simpa only [e] using h
  · let e : S × ℕ+ ≃ powersOf S := {
      toFun := fun p => ⟨(p.1,p.2),p.1.property⟩
      invFun := fun m => (⟨m.val.1,m.property⟩,m.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let := hs.fintype
    refine e.summable_iff.mp ((summable_prod_of_nonneg (fun _ =>
      mul_nonneg (primeWeight_pos _).le (norm_nonneg _))).mpr
      ⟨?_, (hasSum_fintype _).summable⟩)
    rintro ⟨p,hp⟩
    have t : ‖Real.exp ((r - 1/2) * logPrime p)‖ < 1 := by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hr) (logPrime_pos _)
    refine (((summable_pow_mul_geometric_of_norm_lt_one 1 t).mul_left ((logPrime p)^2)
      ).comp_injective PNat.coe_injective).congr (fun j => ?_)
    change (_ : ℝ) * ((j.val : ℝ)^1 * _) = primeWeight (p,j) * ‖primeTime (p,j) * Real.exp (r * primeTime (p,j))‖
    rw [pow_one, ← Real.exp_nat_mul,show (j.val : ℝ) * ((r-1/2) * logPrime p) =
      -primeTime (p,j)/2 + r * primeTime (p,j) by simp [primeTime]; ring,
      Real.exp_add, Real.norm_of_nonneg
        (mul_nonneg (primeTime_pos _).le (Real.exp_pos _).le)]
    unfold primeWeight primeTime
    ring

variable {b : ℝ → ℂ}

def shell (S) (b : ℝ → ℂ) (z : ℂ) := ∫ x : ℝ, (exp (z*x) - 1) * b x ∂betaMeasure S

lemma shell_analytic (hs : S.Finite) (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    {z : ℂ} (hz : z.re < 1/2) :
    AnalyticAt ℂ (shell S b) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hz (show (0:ℝ) < 1/2 by norm_num))
  let d := ‖z‖ + 1
  have hd : 0 ≤ d := by unfold d; positivity
  have u : {w : ℂ | ‖w‖ < d} ∩ {w : ℂ | w.re < r} ∈ 𝓝 z :=
    inter_mem (continuous_norm.continuousAt.eventually_lt
      (continuousAt_const (y := d)) (by simp [d]))
      (continuous_re.continuousAt.eventually_lt continuousAt_const
        ((le_max_left ..).trans_lt hr))
  refine (analytic_integral u (F := fun w (x : ℝ) => (exp (w*x) - 1) * b x)
    (fun w => (by fun_prop : Measurable (fun x : ℝ => (exp (w*x) - 1) * b x)
      ).aestronglyMeasurable) ((beta_x hs hr').const_mul (2*d)) ?_).2
  filter_upwards [betaMeasure_ae_pos S] with x hx
  rintro w ⟨hw : ‖w‖ < d,hw' : w.re < r⟩
  refine ⟨by fun_prop, ?_⟩
  rw [norm_mul]; apply (mul_le_of_le_one_right (norm_nonneg _) (hb x)).trans
  have hi : 1 ≤ Real.exp (r*x) :=
    Real.one_le_exp (mul_nonneg ((le_max_right ..).trans hr.le) hx.le)
  have hi' : ‖w*x‖ ≤ d*x := by
    rw [norm_mul,Complex.norm_of_nonneg hx.le]; gcongr
  by_cases h : ‖w*x‖ ≤ 1
  · apply (norm_exp_sub_one_le h).trans
    calc
      _ ≤ 2 * (d*x) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ d*x by positivity]
  · apply (norm_sub_le ..).trans
    rw [norm_one,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    have hv := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw'.le hx.le)
    nlinarith [mul_le_mul_of_nonneg_right ((not_le.mp h).le.trans hi')
      (Real.exp_pos (r*x)).le]

lemma strip (hs : S.Finite) {r} (h : HasBetaVariation S b r) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | |z.im| < 1 / 2} ∧ ∀ t : ℝ, F t = r t := by
  let c x := conj (b x)
  refine ⟨fun z => ↑(r 0) - (shell S b (-I*z) + shell S c (I*z)), ?_, ?_⟩
  · intro z hz
    change |z.im| < 1/2 at hz
    have k := abs_lt.mp hz
    have ip : (-I*z).re < 1/2 := by simpa using k.2
    have ineg : (I*z).re < 1/2 := by simp; linarith [k.1]
    refine analyticAt_const.sub ((AnalyticAt.comp (f := fun z => -I*z) (g := shell S b) (x := z)
      (shell_analytic hs h.measurable h.bound ip) (analyticAt_const.mul analyticAt_id))
      |>.add (AnalyticAt.comp (f := fun z => I*z) (g := shell S c) (x := z) (shell_analytic hs
        (continuous_conj.measurable.comp h.measurable)
        (fun x => (norm_conj _).le.trans (h.bound x)) ineg)
        (analyticAt_const.mul analyticAt_id)))
  intro t
  dsimp only
  have e : shell S c (I*t) = conj (betaOsc S b t) := by
    simp [shell,c,betaOsc,← integral_conj,← exp_conj]
  rw [h.eq t,e]
  change (r 0 : ℂ) - (betaOsc S b t + _) = _
  rw [add_conj]
  push_cast
  rfl

end Optics

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
