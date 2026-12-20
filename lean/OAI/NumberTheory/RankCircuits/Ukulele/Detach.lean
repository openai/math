module
public import OAI.NumberTheory.RankCircuits.Square.RowHt
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke
set_option synthInstance.maxSize 4096

open Real Module NumberField
variable {I K : Type} [Field K] [NumberField K] [Fintype I]

theorem det_bound [DecidableEq I] (A : Matrix I I K) :
    house A.det ≤ Nat.card I * ((Nat.card I : ℝ) + rowHt A) := by
  have := rowHt_nonneg A
  apply house_le.mpr
  refine ⟨by positivity,fun σ => ?_⟩
  let abv := (NormedField.toAbsoluteValue ℂ).comp σ.injective
  have h (i j) : abv (A i j) ≤ exp (rowHt A) :=
    le_trans (Finset.single_le_sum (f := fun j => ‖σ (A i j)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ _)) (le_rowHt A σ i)
  apply (Matrix.det_le h).trans
  rw [nsmul_eq_mul, exp_nat_mul, exp_add, mul_pow, Nat.card_eq_fintype_card]
  gcongr
  have b : ((Fintype.card I).factorial : ℝ) ≤ (Fintype.card I : ℝ) ^ Fintype.card I := by
    exact_mod_cast Nat.factorial_le_pow _
  apply b.trans
  gcongr
  exact le_of_add_le_of_nonneg_left (add_one_le_exp _) zero_le_one

/-- Adjugate trick with determinant height bound. -/
theorem detach [DecidableEq I] {A : Matrix I I K}
    (a : Integral A) (h : Function.Injective A.mulVec) :
    ∃ (x : K) (B : Matrix I I K), x ≠ 0 ∧ IsIntegral ℤ x ∧
      house x ≤ Nat.card I * ((Nat.card I : ℝ) + rowHt A) ∧
      Integral B ∧ A * B = x • 1 := by
  let f := algebraMap (𝓞 K) K
  let C : Matrix I I (𝓞 K) := Matrix.of fun i j => ⟨_,a i j⟩
  have e : f.mapMatrix C = A := rfl
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det] at h
  refine ⟨_,_,h.ne_zero,?_,det_bound _,?_,Matrix.mul_adjugate A⟩
  · rw [← e,← RingHom.map_det]
    exact C.det.property
  · rw [← e,← RingHom.map_adjugate]
    exact fun i j => (C.adjugate i j).property

/-- Divisibility modulo a dyadic power, via norm. -/
theorem clicks {x : K} (a : IsIntegral ℤ x) (ne : x ≠ 0) {r : ℕ}
    (dyad : ∃ b : ℕ, r = 2^b) (j : ℕ) {k : ℕ}
    (h : finrank ℚ K * house x ≤ k * log r) :
    ∃ y z : K, IsIntegral ℤ y ∧ IsIntegral ℤ z ∧
      (r : K)^k = x*y + (r : K)^j*z := by
  let t : 𝓞 K := ⟨x,a⟩
  let P := Ideal.span {t}
  have pn : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (fun e => ne
    (congrArg (fun t : 𝓞 K => (t : K)) e))
  let n := Ideal.absNorm P
  have np : 0 < n := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr pn)
  have nb : n ≤ r^k := by
    have p : 0 < (r : ℝ) := by rcases dyad with ⟨b,rfl⟩; positivity
    rw [show n = _ from Ideal.absNorm_span_singleton t, ← Nat.cast_le (α := ℝ),
      Nat.cast_pow,← exp_log p,← exp_nat_mul]
    apply le_trans _ (exp_le_exp.mpr h)
    have norm := Algebra.norm_eq_prod_embeddings ℚ ℂ (t : K)
    rw [← Algebra.coe_norm_int,map_intCast] at norm
    simpa using calc
      ‖((Algebra.norm ℤ t : ℤ) : ℂ)‖ = _ := congrArg (‖·‖) norm
      _ ≤ ∏ _σ : K →ₐ[ℚ] ℂ, exp (house x) := by
        rw [norm_prod]; gcongr with σ
        exact le_house σ.toRingHom x
      _ = exp (finrank ℚ K * house x) := by simp [exp_nat_mul]
  have d : n.gcd (r^j) ∣ r^k := by
    have w := Nat.gcd_dvd_right n (r^j)
    have bnd := le_trans (Nat.le_of_dvd np (Nat.gcd_dvd_left n (r^j))) nb
    rcases dyad with ⟨b,rfl⟩
    rw [← pow_mul] at w bnd ⊢
    obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp w
    rw [e,← pow_mul] at bnd ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide)).mp bnd)
  obtain ⟨v,e⟩ := d
  obtain ⟨u,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem P)
  have c : (n : K) = x * (u : K) := by
    simpa using! congrArg (fun t : 𝓞 K => (t : K)) eq
  refine ⟨(u : K) * n.gcdA (r^j) * v, n.gcdB (r^j) * (v : K),
    (u.property.mul (isIntegral_intCast _)).mul (isIntegral_natCast v),
    (isIntegral_intCast _).mul (isIntegral_natCast v),?_⟩
  have g : (n.gcd (r^j) : K) = n * n.gcdA (r^j) + (r:K)^j * n.gcdB (r^j) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab n (r^j)
  rw [← Nat.cast_pow, e, Nat.cast_mul,g,c]
  ring

end OAI.NumberTheory.RankCircuits.Square.Uke
