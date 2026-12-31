module

public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.ArchNoZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Absolute
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Cutoff
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Tails
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.ExplicitData.ExplicitDefs
import OAI.NumberTheory.Langlands.Deduction
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArchReal

/-! # Calibration and assembly of regularization -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open _root_.MeasureTheory
open scoped ComplexConjugate

private theorem arch_conj_even (h : ℝ → ℂ) (he : ∀ x, h (-x) = h x) :
    conj (archDist 0 (fun x => conj (h (-x)))) = archDist 0 h := by
  rw [archDist, archDist, map_add, map_mul, map_neg, ← digammaℝ_conj, map_one,
    ← integral_conj]
  simp [archIntegrand, ← Complex.exp_conj, map_ofNat, he]

private theorem bump_prime (m : Nat.Primes × ℕ+) : bump (primeTime m) = 0 := by
  apply bump_vanish
  refine le_trans ?_ ((logPrime_le_primeTime m).trans (le_abs_self _))
  have h : (2:ℝ) ≤ (m.1 : ℕ) := by exact_mod_cast m.1.prop.two_le
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at e
  exact le_trans (by linarith) (Real.log_le_log (by norm_num) h)

public theorem trace_bump (D : ExplicitData) (hc : D.logQ = 0)
    (hs : ∀ f, D.shiftSum f = f 0) :
    D.trace bump = 2 * archDist 0 bump := by
  simp only [ExplicitData.trace, ExplicitData.half, ExplicitData.primeTerm]
  have hg : ∀ m, bump (-primeTime m) = 0 := fun m => by rw [bump_even, bump_prime]
  simp [bump_prime, hg, hc, hs, arch_conj_even bump bump_even, two_mul]

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [ContactMarginal K] [ArchNoZero K]

public theorem archMass : ArchMass K := by
  apply archMass_of_marginal
  · intro x v hx
    rw [ContactMarginal.positive, hx]
    rfl
  · exact fun x _ hx => ArchNoZero.eq_zero x hx

variable [Wave K] [WaveContact K] [Wave.Tails K]

public theorem hasCutoff : Cutoff K := cutoff (archMass K)

variable [Wave.Laws K] [Wave.NoDiffusion K]

public theorem finish [PrimeDistribution K] (c : Calibrated K) :
    Absolute K ∧ Laws K := by
  have := absolute Wave.Laws.basic c (archMass K)
  exact ⟨this, laws (archMass K)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
