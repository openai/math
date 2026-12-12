module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Graphs
import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import all OAI.NumberTheory.Transcendence.IteratedPeriods.JetGenerationProof
import all OAI.NumberTheory.Transcendence.IteratedPeriods.KummerFiltrationExperiments

/-!
# Log ratios

*Arithmetic estimates* 8.9, log ratios as a dense source. Uses `OAI.NumberTheory.Transcendence.Schanuel.Osculation`
logarithm series; also reuses a theorem (private there) from
`OAI.NumberTheory.Transcendence.IteratedPeriods.RealizedFiltrationTests`, using import-all rather than porting.
The uniformizer calculation is essentially in `OAI.NumberTheory.Transcendence.Schanuel.Osculation.DetectsScalars`.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Filter PowerSeries
open scoped _root_.Topology LaurentSeries

variable {K : IntermediateField ℚ ℂ}

private def Logarithm (f : K⟦X⟧) : Prop :=
  ∃ (p : Polynomial K) (L : ℂ → ℂ), p.eval 0 = 1 ∧ AnalyticAt ℂ L 0 ∧ L 0 = 0 ∧
    taylorSeries 0 L = PowerSeries.map (algebraMap K ℂ) f ∧
    ∀ᶠ s in 𝓝 (0 : ℂ), Complex.exp (L s) = p.eval₂ (algebraMap K ℂ) s

private lemma Logarithm.add {f g : K⟦X⟧} (hf : Logarithm f) (hg : Logarithm g) :
    Logarithm (f + g) := by
  obtain ⟨p,L,h,a,h0,t,hL⟩ := hf
  obtain ⟨q,M,k,b,k0,u,hM⟩ := hg
  refine ⟨p*q,L+M,by simp [h,k],a.add b,by simp [h0,k0],?_,?_⟩
  · rw [taylorSeries_add a b,t,u,map_add]
  filter_upwards [hL,hM] with s x y
  rw [Pi.add_apply,Complex.exp_add,x,y,Polynomial.eval₂_mul]

open OAI.NumberTheory.Transcendence.Schanuel.Osculation

private lemma logarithm (b : K) : Logarithm (logLine b) := by
  let p : Polynomial K := 1 + Polynomial.X * Polynomial.C b
  refine ⟨p,fun s => Complex.log (1+s*(b:ℂ)),by simp [p],?_,by simp,?_,?_⟩
  · exact .clog (by fun_prop) (by simp)
  · rw [OAI.NumberTheory.Transcendence.IteratedPeriods.taylorSeries_log_one_add_mul,map_logLine]; rfl
  have c : ContinuousAt (fun s => 1+s*(b:ℂ)) 0 := by fun_prop
  filter_upwards [c.eventually_ne (y := 0) (by simp)] with s hs
  rw [Complex.exp_log hs]
  simp [p]
  exact mul_comm ..

private lemma Logarithm.period {f : K⟦X⟧} (hf : Logarithm f)
    {ζ : K} {r : ℚ} (ne : ζ ≠ 1)
    (hx : Complex.exp (r * (2 * Real.pi * Complex.I)) = (ζ:ℂ)) :
    IsLogPeriod ζ r f := by
  obtain ⟨p,L,h,a,h0,t,hL⟩ := hf
  refine ⟨p * Polynomial.C ζ,L,by simp [h],a,h0,t,?_⟩
  have c := a.continuousAt.cexp.mul_const (ζ:ℂ)
  have n : Complex.exp (L 0) * (ζ:ℂ) ≠ 1 := by simpa [h0]
  filter_upwards [c.eventually_ne n,hL] with s nd eq
  dsimp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← eq]
  have key : Complex.exp (L s + r * (2 * Real.pi * Complex.I)) =
      Complex.exp (L s) * (ζ:ℂ) := by rw [Complex.exp_add,hx]
  exact ⟨key ▸ Complex.exp_ne_zero _,nd,key⟩

lemma ratios {ζ : K} {r : ℚ} (ne : ζ ≠ 1)
    (hx : Complex.exp (r * (2 * Real.pi * Complex.I)) = (ζ:ℂ)) :
    ∃ (S : Set K⟦X⟧) (d : K⟦X⟧), Rich S ∧ d ≠ 0 ∧ IsLogPeriod ζ r d ∧
      ∀ a ∈ S, IsLogPeriod ζ r (a*d) := by
  refine ⟨{a | Logarithm (a * logLine 1)},logLine 1,⟨?_,?_⟩,
    logLine_one_ne_zero, (logarithm 1).period ne hx,
    fun _ h => Logarithm.period h ne hx⟩
  · intro b
    refine ⟨logSlope b, ?_, constant_logSlope b⟩
    change Logarithm _
    rw [logSlope_mul]
    exact logarithm b
  · have hz : constantCoeff (1 + logSlope (-1 : K)) = 0 := by simp [constant_logSlope]
    have h : coeff 1 (1 + logSlope (-1 : K)) ≠ 0 := by norm_num [coeff_one_logSlope]
    obtain ⟨u,e⟩ := X_dvd_iff.mpr hz
    rw [e, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply] at h
    refine ⟨(isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).unit,?_⟩
    change Logarithm (X * u * _)
    rw [← e, add_mul, one_mul, logSlope_mul]
    exact (logarithm _).add (logarithm _)

-- adapted from an induction in OAI.NumberTheory.Transcendence.Schanuel.Osculation.Knots (mulComm_rich)
lemma Rich.dense {k : Type} [Field k] {S : Set k⟦X⟧} (rich : Rich S)
    (a : k⟦X⟧) (j : ℕ) :
    ∃ b ∈ Subring.closure S, X ^ j ∣ a - b := by
  induction j generalizing a with
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | succ j ih =>
    obtain ⟨b,hb,e⟩ := rich.onto (constantCoeff a)
    obtain ⟨u,hu⟩ := rich.uniformizer
    have d : X * u.val ∣ X := by simp
    obtain ⟨c,h⟩ := d.trans <| X_dvd_iff.mpr
      (show constantCoeff (a - b) = 0 by rw [map_sub,e,sub_self])
    obtain ⟨b',hb',h'⟩ := ih c
    refine ⟨b + X * u.val * b', add_mem (Subring.subset_closure hb)
      (mul_mem (Subring.subset_closure hu) hb'), ?_⟩
    rw [← sub_sub,h,← mul_sub,pow_succ']
    exact mul_dvd_mul (dvd_mul_right ..) h'

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
