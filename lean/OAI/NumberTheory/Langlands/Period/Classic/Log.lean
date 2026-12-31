module
public import OAI.NumberTheory.Langlands.Period.Classic.S.Semistable
public import OAI.NumberTheory.Langlands.Period.Classic.DeRham
public import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog
public import OAI.NumberTheory.Langlands.PeriodAux.BanachQuotient

/-!
# Identifying the periods t and X
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable [Theory] [WittData]

variable [Theta] [PeriodRings] [PeriodRingFacts] [PeriodRealization]

namespace deRham

open ArithmeticGeometry.Langlands RingTheory.Langlands

variable (p)

/-- [ε]. -/
def unity : BdRPlus p :=
  BdRPlus.ofAinf p (WittVector.teichmuller p (Tilt.eps p))

/-- [p^♭]/p. -/
def ratio : BdRPlus p :=
  (p:ℚ_[p])⁻¹ • BdRPlus.ofAinf p (WittVector.teichmuller p (Tilt.pFlat p))

lemma ratio_eq : ratio p = BdRPlus.ofCircle p (BSt.ratio p) := by
  rw [ratio,BdRPlus.ofAinf_apply,B.ofWitt_teichmuller,BSt.ratio,map_smul]

lemma theta_ratio : BdRPlus.theta p (ratio p) = 1 := by
  rw [ratio_eq,BdRPlus.theta_ofCircle,Build.theta_ratio]

lemma theta_unity : BdRPlus.theta p (unity p) = 1 := by
  rw [unity,BdRPlus.ofAinf_apply,B.ofWitt_teichmuller,
    BdRPlus.theta_ofCircle,theta_teich,Tilt.sharp_eps]

lemma semistable_period :
    ∃ z, S.embed p Polynomial.X = algebraMap (BdRPlus p) (BdR p) z ∧
      ∀ n : ℕ, BdRPlus.t p ^ n ∣ z - logTrunc (ratio p) n := by
  refine ⟨_,?_,fun n => (BdRPlus.dvr p).log_mod (theta_ratio p) n⟩
  rw [ratio_eq,S.embed_X,Build.logVar,BSt.map_z]

lemma period [TLaws] (n : ℕ) :
    BdRPlus.t p ^ n ∣ BdRPlus.t p - logTrunc (unity p) n := by
  let u : circle p := t ..
  let x : circle p := B.teich p _ (Tilt.eps p).val
  have ht : Tendsto (logTrunc x) atTop (𝓝 u) := by
    have hs : Summable (pLogTerm x) :=
      B.summable_logTeich (near_one_of_sharp (by simp))
    have he : ∑' n, pLogTerm x n = u := by
      change B.logTeich p .unit (Tilt.eps p).val = u
      simpa only [Tilt.epsPow_one,PadicInt.coe_one,one_smul]
        using logTeich_epsPow (I := .unit) (1 : ℤ_[p])
    rw [← he]; exact hs.hasSum.tendsto_sum_nat
  have hx : u ∣ 1 - x := (theta_eq_zero_iff _).mp (by simp [x])
  have hd : u ^ n ∣ u - logTrunc x n := by
    apply Ideal.mem_span_singleton.mp
    refine (PeriodAux.closed_span _).mem_of_tendsto (ht.sub_const _) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact Ideal.mem_span_singleton.mpr
      ((pow_dvd_pow u n.le_succ).trans (logTrunc_approx hx hm))
  rw [unity,BdRPlus.ofAinf_apply,B.ofWitt_teichmuller,← BdRPlus.ofCircle_t,
    ← map_logTrunc ℚ_[p],← map_pow,← map_sub]
  exact map_dvd _ hd
