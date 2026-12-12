module

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal flows with free inputs

Given a family of vector fields and input series, form the unique
trajectory determined by the ODE `Flow.deriv`. We prove multiplicativity
without hypotheses of involutivity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Flow
open PowerSeries

variable {k F R I : Type} [Field k] [Field F] [Algebra k F]
  [CommRing R] [Algebra F R] [Fintype I]
  (D : I → Derivation k F F) (u : I → R⟦X⟧)

-- The (n+1)-st coefficient is determined by the n-th coefficient
-- of the RHS of the ODE.
private def coeffs : ℕ → F → R
  | 0, z => algebraMap F R z
  | n + 1, z =>
      (∑ i, ∑ p ∈ Finset.antidiagonal n,
        coeff p.1 (u i) * (if p.2 ≤ n then coeffs p.2 (D i z) else 0)) *
        algebraMap F R ((n : F) + 1)⁻¹
termination_by n _ => n

private def f (z : F) : R⟦X⟧ := mk (fun n => coeffs D u n z)

private lemma f_zero (z : F) : coeff 0 (f D u z) = algebraMap F R z := by
  rw [f, coeff_mk, coeffs]

private lemma f_succ (z : F) (n : ℕ) :
    coeff (n + 1) (f D u z) =
      (∑ i, coeff n (u i * f D u (D i z))) * algebraMap F R ((n : F) + 1)⁻¹ := by
  rw [f, coeff_mk, coeffs]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [ite_eq_left (by omega), f, coeff_mk]

lemma coeff_mul_congr {u v z w : R⟦X⟧} {n : ℕ}
    (hu : ∀ m ≤ n, coeff m u = coeff m v)
    (hz : ∀ m ≤ n, coeff m z = coeff m w) :
    coeff n (u * z) = coeff n (v * w) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hu _ (by omega), hz _ (by omega)]

private lemma f_add (x y : F) : f D u (x + y) = f D u x + f D u y := by
  ext n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases n with
    | zero => rw [map_add, f_zero, f_zero, f_zero, map_add]
    | succ n =>
      rw [map_add, f_succ, f_succ, f_succ, ← add_mul, ← Finset.sum_add_distrib]
      refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [← map_add, ← mul_add, map_add (D i)]
      exact coeff_mul_congr (fun _ _ => rfl) fun m hm => ih m (by omega) _ _

private lemma f_zero_arg : f D u 0 = 0 :=
  add_left_cancel (a := f D u 0) (by rw [add_zero, ← f_add, add_zero])

private lemma f_base (a : k) :
    f D u (algebraMap k F a) = C (algebraMap F R (algebraMap k F a)) := by
  ext n
  cases n with
  | zero => rw [f_zero]; simp
  | succ n =>
    rw [f_succ]
    simp [f_zero_arg]

variable [CharZero F]

private lemma coeff_shift (F : Type) [Field F] [CharZero F] [Algebra F R]
    (n : ℕ) (x : R⟦X⟧) :
    coeff (n + 1) x = coeff n (d⁄dX x) * algebraMap F R ((n : F) + 1)⁻¹ := by
  have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h := congrArg (algebraMap F R) (mul_inv_cancel₀ hn)
  rw [map_mul, map_add, map_one, map_natCast] at h
  rw [coeff_derivative, mul_assoc, h, mul_one]

private lemma f_deriv (z : F) : d⁄dX (f D u z) = ∑ i, u i * f D u (D i z) := by
  ext n
  have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h := congrArg (algebraMap F R) (inv_mul_cancel₀ hn)
  rw [map_mul, map_add, map_one, map_natCast] at h
  rw [coeff_derivative, f_succ, map_sum, mul_assoc, h, mul_one]

-- Differentiate both sides and compare, using lower-order coefficients only.
private lemma f_mul (x y : F) : f D u (x * y) = f D u x * f D u y := by
  ext n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases n with
    | zero =>
      rw [f_zero, coeff_zero_eq_constantCoeff, map_mul, map_mul,
        ← coeff_zero_eq_constantCoeff, f_zero, f_zero]
    | succ n =>
      rw [f_succ, coeff_shift F n, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        f_deriv, f_deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum]
      refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, f_add,
        mul_left_comm (f D u x), mul_left_comm (f D u y), ← mul_add]
      refine coeff_mul_congr (fun _ _ => rfl) fun m hm => ?_
      rw [map_add, map_add, ih m (by omega) x, ih m (by omega) y]

/-- Flow with input u. -/
def run : F →+* R⟦X⟧ where
  toFun := f D u
  map_one' := by simpa using f_base D u 1
  map_zero' := f_zero_arg D u
  map_add' := f_add D u
  map_mul' := f_mul D u

lemma start (z : F) : coeff 0 (run D u z) = algebraMap F R z := f_zero D u z

lemma step (z : F) (n : ℕ) :
    coeff (n + 1) (run D u z) =
      (∑ i, coeff n (u i * run D u (D i z))) * algebraMap F R ((n : F) + 1)⁻¹ :=
  f_succ D u z n

lemma base (a : k) :
    run D u (algebraMap k F a) = C (algebraMap F R (algebraMap k F a)) :=
  f_base D u a

lemma deriv (z : F) : d⁄dX (run D u z) = ∑ i, u i * run D u (D i z) := f_deriv D u z

lemma map_run {T : Type} [CommRing T] [Algebra F T] (φ : R →ₐ[F] T) (z : F) :
    map φ.toRingHom (run D u z) = run D (fun i => map φ.toRingHom (u i)) z := by
  ext n
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_map, start, start]; exact φ.commutes z
    | succ n =>
      have e a : φ.toRingHom (algebraMap F R a) = algebraMap F T a := φ.commutes a
      rw [coeff_map, step, step, map_mul, map_sum, e]
      refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [← coeff_map, map_mul]
      exact coeff_mul_congr (fun _ _ => rfl) (fun m hm => ih m (by omega) _)

/-- Under a frame change and corresponding substitution on the inputs,
the flow is unchanged. A truncated identity suffices on inputs. -/
lemma change_frame (E : I → Derivation k F F) (v : I → R⟦X⟧) (b : I → I → F)
    (hE : ∀ j z, E j z = ∑ i, b i j * D i z) (N : ℕ)
    (hu : ∀ i n, n < N → coeff n (u i) =
      coeff n (∑ j, v j * run E v (b i j))) (z : F)
    (n : ℕ) (hn : n ≤ N) :
    coeff n (run D u z) = coeff n (run E v z) := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [start, start]
    | succ n =>
      rw [step, step]
      refine congrArg (· * _) ?_
      calc
        _ = ∑ i, coeff n ((∑ j, v j * run E v (b i j)) * run E v (D i z)) := by
          exact Finset.sum_congr rfl fun i _ =>
            coeff_mul_congr (fun m hm => hu i m (by omega))
              (fun m hm => ih m (by omega) _ (by omega))
        _ = _ := by
          simp only [hE, Finset.sum_mul, map_sum, Finset.mul_sum, map_mul, mul_assoc]
          rw [Finset.sum_comm]

end OAI.NumberTheory.Vojta.Geometry.Arc.Flow
