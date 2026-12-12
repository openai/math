module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

section Analytic

/-- Charts are the open unit balls of `E × ℂ`. Here we record only maps
`f` locally representing a map to the quotient of `E` by periods, and
two projectively defined quantities. The compactness assumption
`reduces` will come from reduction to a fundamental domain. -/
structure FiberCharts (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  f : ι → E × ℂ → E
  u : ι → E × ℂ → ℂ × ℂ
  v : ι → E × ℂ → ℂ × ℂ
  periods : AddSubgroup E
  periods_closed : IsClosed (periods : Set E)
  periods_discrete : DiscreteTopology periods
  analytic_f (i) : AnalyticOnNhd ℂ (f i) (Metric.ball 0 1)
  analytic_u (i) : AnalyticOnNhd ℂ (u i) (Metric.ball 0 1)
  analytic_v (i) : AnalyticOnNhd ℂ (v i) (Metric.ball 0 1)
  u_ne_zero (i) : ∀ x ∈ Metric.ball 0 1, u i x ≠ 0
  v_ne_zero (i) : ∀ x ∈ Metric.ball 0 1, v i x ≠ 0
  reduces : ∃ (s : Finset ι) (r : ℝ), r < 1 ∧ ∀ i, ∀ x ∈ Metric.ball 0 1,
    ∃ j ∈ s, ∃ y ∈ Metric.closedBall 0 r, f i x - f j y ∈ periods ∧
      (∃ a : ℂ, u i x = a • u j y) ∧ (∃ a : ℂ, v i x = a • v j y)

/-- If `p` is a local family of fiber points over `t` then along the central
curve germ `p (0,z)` the two projective quantities are algebraically
dependent. -/
def FiberRelation : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Countable ι]
    (C : FiberCharts E ι) (i : ι) (p : E × ℂ → E × ℂ),
    p 0 = 0 →
    AnalyticAt ℂ p 0 →
    (∀ᶠ t in 𝓝 0, C.f i (p t) = t.1) →
    (C.u i 0).2 ≠ 0 → (C.v i 0).2 ≠ 0 →
    ∃ (n : ℕ) (a : Fin n → Fin n → ℂ), a ≠ 0 ∧ ∀ᶠ z : ℂ in 𝓝 0,
      let u := C.u i (p (0,z))
      let v := C.v i (p (0,z))
      ∑ j, ∑ k, a j k * (u.1 / u.2)^j.val * (v.1 / v.2)^k.val = 0

end Analytic

/-- The power series of the primitive in variable q. -/
def Newform.logSeries (f : Newform) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => f.a n / n)

/-- Coefficients in ℤ[1/D] for some D. -/
def HasFinitePrimes (Q : PowerSeries ℂ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ n, Q.coeff n ∈ Subring.closure {(D : ℂ)⁻¹}

def Newform.substSpan (f : Newform) : Submodule ℂ (PowerSeries ℂ) :=
  Submodule.span ℂ {F | ∃ Q : PowerSeries ℂ, Q.constantCoeff = 0 ∧
    HasFinitePrimes Q ∧ f.logSeries.subst Q = F}

/-- The ASD-type rigidity result. -/
def ASDRigidity : Prop :=
  ∀ f g : Newform, g.logSeries ∈ f.substSpan → f = g

open scoped ComplexConjugate in
/-- Upstream input for `ASDRigidity`. -/
class PrimeHeckeTheory : Prop where
  clears (f : Newform) : ∃ D : ℕ, 0 < D ∧ ∀ n, IsIntegral ℤ ((D : ℂ) * f.a n)
  strong (f g : Newform) :
    (∀ᶠ p : ℕ in atTop, p.Prime → f.a p = g.a p ∧ f.eps p = g.eps p) → f = g
  conjugate (f : Newform) {p : ℕ} (hp : p.Prime) (good : ¬p ∣ f.level) :
    conj (f.a p) = (f.eps p)⁻¹ * f.a p

/-! ### Elementary Hecke utilities -/

/-- Divisor sum for the n-th coefficient under the m-th Hecke operator;
`b d` will be d times the character in weight two. -/
def heckeCoeff (b a : ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ d ∈ (m.gcd n).divisors, b d * a (m/d * (n/d))

theorem heckeCoeff_prime (b a : ℕ → ℂ) (hb : b 1 = 1) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    heckeCoeff b a p n = a (p*n) + b p * (if p ∣ n then a (n/p) else 0) := by
  unfold heckeCoeff
  by_cases h : p ∣ n
  · rw [Nat.gcd_eq_left h, hp.divisors, Finset.sum_pair hp.ne_one.symm]
    simp [hb, h, Nat.div_self hp.pos]
  · rw [(hp.coprime_iff_not_dvd.mpr h).gcd_eq_one, Nat.divisors_one]
    simp [hb, h]

namespace Newform

variable (f : Newform)

theorem prime_coeff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    f.a p * f.a n = f.a (p * n) + p * f.eps p * (if p ∣ n then f.a (n/p) else 0) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [a_zero]
  exact (f.hecke p n hp.pos hn).trans
    (heckeCoeff_prime (fun d => d * f.eps d) f.a (by simp) hp n)

theorem eps_ne_zero {p : ℕ} (hp : p.Prime) (good : ¬p ∣ f.level) : f.eps p ≠ 0 := by
  rwa [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]

open scoped ComplexConjugate

theorem eps_conj (u : ZMod f.level) : conj (f.eps u) = (f.eps u)⁻¹ := by
  change star _ = _
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]

theorem ppow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    f.a (p^(r+2)) = f.a p * f.a (p^(r+1)) - p * f.eps p * f.a (p^r) := by
  rw [pow_succ', prime_coeff _ hp, ite_eq_left (dvd_pow_self _ (Nat.succ_ne_zero _))]
  rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos, add_sub_cancel_right]

theorem conj_ppow [PrimeHeckeTheory] {p : ℕ} (hp : p.Prime) (good : ¬p ∣ f.level) (r : ℕ) :
    conj (f.a (p^r)) = (f.eps p)⁻¹ ^ r * f.a (p^r) := by
  have h := PrimeHeckeTheory.conjugate f hp good
  induction r using Nat.twoStepInduction with
  | zero => simp [a_one]
  | one => simpa only [pow_one]
  | more r ih ih' =>
    rw [ppow _ hp, map_sub, map_mul, map_mul, map_mul, map_natCast, eps_conj,
        h, ih, ih']
    linear_combination ((f.eps p)⁻¹ ^ (r+1) * (p : ℂ) * f.a (p^r)) *
      inv_mul_cancel₀ (eps_ne_zero f hp good)

end Newform

end OAI.NumberTheory.Transcendence.MixedTate.Modular
