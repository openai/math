module
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.NumberTheory.RankCircuits.XL.Classic.Parts
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Goal
public import OAI.NumberTheory.RankCircuits.XL.Auto.Divs
public import OAI.NumberTheory.RankCircuits.XL.North.Sky

/-! Rendering periodic polynomial lifts of torsion tile weights. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi Auto North

namespace Duet

def Double (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if 2 ∣ n then a (n / 2) else 0

/-- A probe of depth r, cost d. -/
structure Probe (p : Nat.Primes) (a : ℕ → ℤ) (N r d : ℕ) where
  weight : X → Divs p
  quad (n : ℕ) : Double a n • Divs.coin p r = ∑ x ∈ tiles n, sign x • weight x
  cut (x) : ¬(∀ i, res N x i ≠ 0) → weight x = 0
  poly : R N → MvPolynomial (Fin 4) ℚ_[p]
  degree (j) : (poly j).totalDegree ≤ d
  lift (u : ℕ) (hu : u ≡ 1 [MOD N]) (x : X) :
    Divs.reduce p ((poly (res N x)).eval (fun i => (u : ℚ_[p]) * x i)) = weight x

def embed (p : Nat.Primes) : ℚ_[p] →+* ℂ :=
  (beam p).symm.toAlgHom.toRingHom.comp (algebraMap ℚ_[p] (QL p))

def loud (p : Nat.Primes) : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue (QL p)).comp
    ((beam p).toAlgHom.toRingHom.injective)

theorem loud_apply (p : Nat.Primes) (x) : loud p x = ‖beam p x‖ := rfl

theorem loud_nonarch (p : Nat.Primes) : IsNonarchimedean (loud p) := by
  intro x y
  rw [loud_apply, loud_apply, loud_apply, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

theorem loud_embed (p : Nat.Primes) (x : ℚ_[p]) :
    loud p (embed p x) = ‖x‖ := by
  change ‖beam p ((beam p).symm (algebraMap ℚ_[p] (QL p) x))‖ = _
  rw [AlgEquiv.apply_symm_apply, norm_algebraMap']

theorem loud_p (p : Nat.Primes) : loud p p.val = (p:ℝ)⁻¹ := by
  simpa only [map_natCast, Padic.norm_p] using loud_embed p p.val

namespace Probe

variable {p : Nat.Primes} {a : ℕ → ℤ} {N r d : ℕ}
variable (P : Probe p a N r d)

def raw (u : ℕ) (x : X) : ℚ_[p] :=
  if ∀ i, res N x i ≠ 0 then
    (P.poly (res N x)).eval (fun i => (u : ℚ_[p]) * x i)
  else 0

theorem raw_reduce {u} (hu : u ≡ 1 [MOD N]) (x : X) :
    Divs.reduce p (P.raw u x) = P.weight x := by
  rw [raw]
  split
  · exact P.lift u hu x
  · next h => rw [P.cut _ h, map_zero]

def aggregate (u n : ℕ) : ℚ_[p] :=
  ∑ x ∈ tiles n, (sign x) • P.raw u x

theorem estimate {u} (hu : u ≡ 1 [MOD N]) (n : ℕ) :
    ‖(Double a n : ℚ_[p]) - (p:ℚ_[p]) ^ r * P.aggregate u n‖ ≤ (p : ℝ)⁻¹ ^ r := by
  let x := ((p:ℚ_[p]) ^ r)⁻¹ * Double a n - P.aggregate u n
  have h : ‖x‖ ≤ 1 := by
    rw [← Divs.reduce_zero_iff]
    unfold x aggregate
    rw [mul_comm, ← zsmul_eq_mul, map_sub, map_zsmul, map_sum,
      ← Divs.coin, P.quad]
    simp only [map_zsmul, P.raw_reduce hu, sub_self]
  have hp : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have he : (p:ℚ_[p]) ^ r * x = Double a n - (p:ℚ_[p]) ^ r * P.aggregate u n := by
    unfold x
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hp), one_mul]
  rw [← he, norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) h

def weightC (u : ℕ) :=
  orchestra (embed p) ((p : ℂ)^r) P.poly u

theorem weightC_eq (u : ℕ) (x : X) :
    P.weightC u x = embed p ((p:ℚ_[p])^r * P.raw u x) := by
  rw [weightC, orchestra, raw]
  split <;> simp [scaled]

theorem weightC_render (u n : ℕ) :
    (render (P.weightC u)).coeff n = embed p ((p:ℚ_[p])^r * P.aggregate u n) := by
  rw [coeff_render, aggregate, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.weightC_eq, zsmul_eq_mul, mul_left_comm ((p:ℚ_[p])^r),
    map_mul _ (sign x : ℚ_[p]), map_intCast]

include P in
theorem approx [NeZero N] [Lantern] {d' : ℕ} (hd : d + 2 ≤ d') :
    ApproxAt p (loud p) (N^2) N r d'
      (PowerSeries.expand 2 (by decide) (intSeries a)) := by
  obtain ⟨Q, hq, he⟩ := orchestra_split (embed p) ((p:ℂ)^r) P.poly
    (fun j => (Nat.add_le_add_right (P.degree j) _).trans hd)
  refine ⟨Q, hq, fun u _ hu n => ?_⟩
  have hdbl : (if 2 ∣ n then (a (n/2) : ℂ) else 0) = Double a n := by
    rw [Double]; split <;> simp
  rw [← he u, ← weightC, ← smul_sub, map_smul, map_sub, PowerSeries.coeff_expand,
    coeff_intSeries, hdbl, weightC_render, smul_eq_mul, map_mul, map_pow]
  have hu' : loud p u ≤ 1 := by
    rw [loud_apply, map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  rw [← map_intCast (embed p), ← map_sub, loud_embed]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ ((loud p).nonneg _) hu')).trans (P.estimate hu n)

end Probe
end Duet
end OAI.NumberTheory.RankCircuits.XL.Classic
