module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Table
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Edge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window DirSeries MeasureTheory Set Filter
open scoped Topology
attribute [local instance] Zeta.ratGal

namespace Scalar

def one : Table where
  a _ := 1
  bound _ := by norm_num

lemma tone (s : ℂ) : one.tone s = Zeta.pitch ℚ (s+1/2) := by
  have h : diff one.coeff = fun q => (Zeta.von ℚ q : ℂ) := by
    ext q : 1
    rw [one.coeff_diff]
    simp [one, Zeta.von, Zeta.coeff_rat]
    rfl
  rw [Table.tone, h]
  rfl

def X (s : ℂ) := Zeta.xi ℚ (s+1/2)
def D (s : ℂ) := X s * (s-1/2)

def g (s : ℂ) := deriv (Zeta.regular ℚ) s / Zeta.regular ℚ s

def num (s : ℂ) :=
  (X s * g (s+1/2) - deriv (Zeta.xi ℚ) (s+1/2)) * (s-1/2) + X s

lemma X_diff : Differentiable ℂ X :=
  (Zeta.xi_entire ℚ).comp (differentiable_id.add_const _)

lemma D_diff : Differentiable ℂ D :=
  X_diff.mul (differentiable_id.sub_const _)


variable {s : ℂ}

lemma num_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ num s := by
  have hpos : 0 < (s+1/2).re := by simp; cash
  have hd : DifferentiableOn ℂ (Zeta.regular ℚ) {z | 0 < z.re} :=
    fun z hz => (Zeta.regular_jet ℚ hz).hd.differentiableAt.differentiableWithinAt
  have ha := hd.analyticOnNhd (half_open 0) (s+1/2) hpos
  have hg : DifferentiableAt ℂ g (s+1/2) :=
    (ha.deriv.div ha (Zeta.regular_jet ℚ hpos).nz).differentiableAt
  exact ((((X_diff s).mul (hg.comp s (differentiableAt_id.add_const _))).sub
    (((Zeta.xi_entire ℚ).deriv _).comp s (differentiableAt_id.add_const _))).mul
    (differentiableAt_id.sub_const _)).add (X_diff s)

lemma den_tone (hs : 1/2 < s.re) : D s * one.tone s = num s := by
  have h : 1 < (s+1/2).re := by simp; cash
  have hn : s-1/2 ≠ 0 := by
    rw [sub_ne_zero]
    intro he; rw [he] at hs; norm_num at hs
  rw [tone, D, num, X, g]
  have hr := Zeta.regular_jet ℚ (lt_trans zero_lt_one h)
  rw [hr.hd.deriv, mul_div_cancel_left₀ _ hr.nz, (Zeta.xi_jet ℚ h).hd.deriv,
    Zeta.formGrad, show s+1/2-1 = s-1/2 by ring]
  linear_combination Zeta.xi ℚ (s+1/2) * div_mul_cancel₀ (1:ℂ) hn


def a (S : Set Nat.Primes) (s : ℂ) := num s - D s * (one.hi S).tone s

def b (s : ℂ) := (tentMoment : ℂ) * (X s + D s / (s+1/2))

def rhs (S : Set Nat.Primes) (s : ℂ) := a S s * moment s - b s

variable {S : Set Nat.Primes}

lemma a_diff (hS : Sᶜ.Finite) (hs : 0 ≤ s.re) : DifferentiableAt ℂ (a S) s :=
  (num_diff hs).sub ((D_diff s).mul (one.hi_tone_diff S hS hs))

lemma b_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ b s := by
  have hn : s+1/2 ≠ 0 := by
    intro e
    have : 0 < (s+1/2).re := by simp; cash
    rw [e] at this; exact lt_irrefl _ this
  exact (differentiableAt_const _).mul ((X_diff s).add
    ((D_diff s).div (differentiableAt_id.add_const _) hn))

def polar (s : ℂ) (x : ℝ) :=
  (tentMoment : ℂ) * (Complex.exp ((-(s-1/2))*x) + Complex.exp ((-(s+1/2))*x))


lemma cleared_right (hz : polyBound (Z S)) (hs : 1/2 < s.re) :
    D s * xlap (Z S) s = rhs S s := by
  have hm : (-(s-1/2)).re < 0 := by simp; cash
  have hp : (-(s+1/2)).re < 0 := by simp; cash
  have im := integrableOn_exp_mul_complex_Ioi hm 0
  have ip := integrableOn_exp_mul_complex_Ioi hp 0
  have hii : IntegrableOn (polar s) (Ioi 0) := (im.add ip).const_mul _
  have hint : D s * (∫ x in Ioi 0, polar s x) = b s := by
    have hn : s-1/2 ≠ 0 := fun e => by rw [e, neg_zero] at hm; exact lt_irrefl _ hm
    unfold polar
    rw [integral_const_mul, integral_add im ip, integral_exp_mul_complex_Ioi hm,
      integral_exp_mul_complex_Ioi hp, Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero,
      neg_div_neg_eq, neg_div_neg_eq, mul_left_comm, b, mul_add (D s),
      mul_one_div, mul_one_div, D, mul_div_cancel_right₀ _ hn]

  have he (x : ℝ) : test (kernel S (fun _ => 1)) s x = test (Z S) s x + polar s x := by
    rw [test,test,Z,polar]
    push_cast
    rw [show -(s-1/2)*(x:ℂ)= -s*x+x/2 by ring,
      show -(s+1/2)*(x:ℂ)= -s*x+(-x)/2 by ring,
      Complex.exp_add,Complex.exp_add]
    ring
  have hlow : a S s = D s * (one.lo S).tone s := by
    rw [a, ← den_tone hs, ← one.tone_split S hs, mul_add, add_sub_cancel_right]
  rw [rhs, hlow, mul_assoc, ← one.ker_lap S (fun _ => 1) (fun _ _ => rfl) hs, xlap, xlap]
  simp_rw [he]
  rw [integral_add (test_integrable (continuous_Z S) hz (by cash : 0 < s.re)) hii, mul_add, hint,
    add_sub_cancel_right]

lemma cleared (hS : Sᶜ.Finite) (hz : polyBound (Z S)) (hs : 0 < s.re) :
    D s * xlap (Z S) s = rhs S s := by
  let U := {z : ℂ | 0 < z.re}
  have hl : DifferentiableOn ℂ (fun z => D z * xlap (Z S) z) U :=
    fun z h => ((D_diff z).mul (xlap_diff (continuous_Z S) hz h)).differentiableWithinAt
  have hr : DifferentiableOn ℂ (rhs S) U :=
    fun z h => (((a_diff hS (le_of_lt h)).mul (moment_regular h).2).sub (b_diff (le_of_lt h))).differentiableWithinAt

  refine (hl.analyticOnNhd (half_open 0)).eqOn_of_preconnected_of_eventuallyEq
    (hr.analyticOnNhd (half_open 0)) (half_conn 0) (by simp [U] : (1:ℂ) ∈ U) ?_ hs
  filter_upwards [(half_open (1/2)).eventually_mem (by norm_num)] with z h
  exact cleared_right hz h

theorem lap_bounded (hS : Sᶜ.Finite) (hz : polyBound (Z S)) :
    ∃ C, 0 < C ∧ ∀ᶠ σ in 𝓝[>] 0, |lap (Z S) σ| ≤ C := by
  have hn : D 0 ≠ 0 := mul_ne_zero (by simpa [X] using Zeta.no_real_zero (1/2)) (by norm_num)
  have hd := (D_diff 0).continuousAt
  have hc : ContinuousAt (rhs S) 0 :=
    ((a_diff hS le_rfl).continuousAt.mul moment_cont.continuousAt).sub (b_diff le_rfl).continuousAt
  obtain ⟨C,hC⟩ := exists_gt ‖rhs S 0 / D 0‖
  refine ⟨C, (norm_nonneg _).trans_lt hC, ?_⟩
  have ht : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (hd.eventually_ne hn),
    ht.eventually ((hc.div hd hn).norm.tendsto.eventually (gt_mem_nhds hC))] with σ h hne hb
  change ‖rhs S σ / D σ‖ < C at hb
  rw [← cleared (s := σ) hS hz h, mul_div_cancel_left₀ _ hne, xlap_real, Complex.norm_real] at hb
  exact hb.le

end Scalar

theorem kernelFacts (hp : PNT.Effective) {S : Set Nat.Primes} (hS : Sᶜ.Finite) : KernelFacts S :=
  ⟨patch_bound S hS hp, z_poly S hS hp, Scalar.lap_bounded hS (z_poly S hS hp)⟩

end OAI.NumberTheory.RankCircuits.HW
