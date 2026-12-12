module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Layer
import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan

/-!
# Freeness across weights and E₂ powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

def anomaly : ℂ := 12 * (2 * Real.pi * Complex.I)⁻¹

theorem anomaly_ne : anomaly ≠ 0 :=
  mul_ne_zero (by norm_num) (inv_ne_zero Complex.two_pi_I_ne_zero)

theorem E2_smul (γ : SL(2,ℤ)) (z : ℍ) :
    E2 (γ • z) = denom γ z ^ 2 * E2 z + denom γ z * anomaly * γ 1 0 := by
  have h := Exponential.ME.Modular.E2_slash γ z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ (denom_ne_zero γ z))] at h
  rw [h, anomaly]
  field_simp [denom_ne_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem shears (N : ℕ) (x y : ℤ) (z : ℍ) :
    ∃ γ : SL(2,ℤ), γ ∈ Γ(N) ∧ (γ 1 0 : ℂ) = N * x ∧
      denom γ z = N * x * z + 1 + (N * x) * (N * y) := by
  refine ⟨⟨!![1, N * y; N * x, 1 + N*x*(N*y)], by simp; ring⟩, ?_, by simp, ?_⟩
  · simp
  · simp [denom]
    ring

open Polynomial in
theorem exists_interp {u : ℕ → ℂ} (hu : Function.Injective u) :
    ∃ L : (ℕ → ℂ) →ₗ[ℂ] ℂ[X], ∀ (P : ℂ[X]), L (fun n => P.eval (u n)) = P := by
  let f : ℂ[X] →ₗ[ℂ] (ℕ → ℂ) := LinearMap.pi fun n => (aeval (u n)).toLinearMap
  have hf : f.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro P h
    apply P.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hu).mono ?_
    rintro _ ⟨n,rfl⟩
    simpa [f] using congrFun h n
  obtain ⟨L,hL⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨L, fun P => ?_⟩
  rw [show (fun n => _) = f P from funext (by simp [f])]
  exact LinearMap.congr_fun hL P

def Cov (N k : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ(N), ∀ z : ℍ, f (γ • z) = denom γ z ^ k * f z

open Polynomial

variable {N : ℕ} [NeZero N]

private theorem recover_row (z : ℍ) (x : ℤ) (hx : (x:ℂ) ≠ 0) (J : ℂ) :
    ∃ L : (ℍ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (k i : ℕ) (f), Cov N k f →
        L (E2^i * f) = (J^2 * E2 z + J * anomaly * (N*x))^i * (J^k * f z) := by
  choose γ g b d using fun y : ℕ => shears N x y z
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  obtain ⟨L,hL⟩ := exists_interp (u := fun y => denom (γ y) z) (by
    intro a b hab
    simpa [d, hx, hN] using hab)
  refine ⟨(aeval J).toLinearMap ∘ₗ L ∘ₗ LinearMap.pi
    (fun y => LinearMap.proj (γ y • z)), fun k i f hf => ?_⟩
  let P := (X^2 * C (E2 z) + X * C anomaly * C (N*x : ℂ))^i * (X^k * C (f z))
  change aeval J (L (fun y => E2 (γ y • z)^i * f (γ y • z))) = _
  rw [show (fun y => _) = fun y => P.eval (denom (γ y) z) from
    funext fun y => by rw [E2_smul, hf _ (g y), b]; simp only [P, eval_mul, eval_C, eval_add, eval_pow, eval_X],
    hL]
  simp only [P, map_mul, map_add, map_pow, aeval_X, aeval_C]
  rfl

private theorem scalar_interp {u : ℕ → ℂ} (hu : Function.Injective u) (L : ℂ[X] →ₗ[ℂ] ℂ) :
    ∃ T : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ (w : ℕ → ℂ) (i : ℕ) (c : ℂ),
      (∀ n, w n = u n ^ i * c) → T w = L (X^i) * c := by
  obtain ⟨A,hA⟩ := exists_interp hu
  refine ⟨L ∘ₗ A, fun w i c hw => ?_⟩
  rw [show w = fun n => (c • (X^i)).eval (u n) from funext fun n => by rw [hw]; simp [mul_comm],
    LinearMap.comp_apply, hA, map_smul, smul_eq_mul, mul_comm]

private theorem recover_weight (z : ℍ) (B : ℂ[X] →ₗ[ℂ] ℂ) (J : ℂ) (hJ : J ≠ 0) :
    ∃ L : (ℍ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (k i : ℕ) (f), Cov N k f →
        L (E2^i * f) = J^k * (B (X^i) * f z) := by
  choose A hA using fun x : ℕ =>
    recover_row (N := N) z (x+1) (by exact_mod_cast Nat.succ_ne_zero x) J
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  obtain ⟨T,hT⟩ := scalar_interp (u := fun x => J^2 * E2 z + J * anomaly * (N*(x+1)))
    (by intro a b h; simpa [anomaly_ne,hJ,hN] using h) B
  refine ⟨T ∘ₗ LinearMap.pi A, fun k i f hf => ?_⟩
  rw [LinearMap.comp_apply, hT _ i (J^k * f z) (fun n => by simpa using hA n k i f hf),
    mul_left_comm]

variable (N)

theorem recover (z : ℍ) (A B : ℂ[X] →ₗ[ℂ] ℂ) :
    ∃ L : (ℍ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (k i : ℕ) (f), Cov N k f →
        L (E2^i * f) = A (X^k) * (B (X^i) * f z) := by
  let u (n : ℕ) := ((n+1:ℕ) : ℂ)
  choose R hR using fun n : ℕ =>
    recover_weight (N := N) z B (u n) (by unfold u; exact_mod_cast Nat.succ_ne_zero n)
  obtain ⟨T,hT⟩ := scalar_interp (u := u) (by intro a b h; simpa [u] using h) A
  exact ⟨T ∘ₗ LinearMap.pi R, fun k i f hf => hT _ k _ (fun n => hR n k i f hf)⟩

theorem replace_eval (a b : ℍ → ℂ) (z : ℍ → ℍ) :
    ∃ L : Module.End ℂ (ℍ → ℂ),
      ∀ (k i : ℕ) (f), Cov N k f →
        ∀ w, L (E2^i * f) w = b w ^ i * (a w ^ k * f (z w)) := by
  choose L hL using fun w =>
    recover N (z w) (aeval (a w)).toLinearMap (aeval (b w)).toLinearMap
  exact ⟨LinearMap.pi L, fun k i f hf w => by
    rw [LinearMap.pi_apply, hL _ k i f hf, mul_left_comm]; simp⟩

/-- Extract the coefficient (before multiplying by the E₂ power).
Defined arbitrarily outside mixed forms. -/
@[no_expose] def qmCoeff (k i : ℕ) : Module.End ℂ (ℍ → ℂ) :=
  LinearMap.pi fun z => (recover N z (lcoeff ℂ k) (lcoeff ℂ i)).choose

variable {N}

theorem Cov.qmCoeff_eq {k : ℕ} {f} (h : Cov N k f) (i k' i' : ℕ) :
    qmCoeff N k' i' (E2^i * f) = if k' = k ∧ i' = i then f else 0 := by
  funext z
  rw [qmCoeff, LinearMap.pi_apply, (recover ..).choose_spec k i f h]
  by_cases hk : k' = k <;> by_cases hi : i' = i <;> simp [hk,hi,coeff_X_pow]

end Classicality
end OAI.NumberTheory.Transcendence.Modularity
