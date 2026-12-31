module

public import OAI.NumberTheory.Langlands.Near.Twist
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateOne

/-!
# Gauss norm via Fourier; analytic functions as Tate algebra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open AlgebraicGeometry.Langlands

open Polynomial

section Fourier
variable {A : Type} [NormedCommRing A]

/-- The row controls polynomial coefficients. -/
def Control {X : Type} (z : Row X A) : Prop :=
  ∀ P : Polynomial A, ∀ n, ‖P.coeff n‖ ≤ ‖aeval z P‖

private lemma fourier [IsDomain A] (P : Polynomial A) {N n : ℕ} {r : A}
    (hd : P.natDegree < N) (hn : n < N) (hr : IsPrimitiveRoot r N) :
    (∑ i ∈ Finset.range N, P.eval (r^i) * (r^(N-n))^i) = P.coeff n * (N : A) := by
  have e (i j : ℕ) : (r ^ i)^j * (r^(N-n))^i = (r^j * r^(N-n))^i := by
    rw [mul_pow, ← pow_mul r i j, mul_comm i, pow_mul]
  simp_rw [eval_eq_sum_range' hd, Finset.sum_mul, mul_assoc, e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have u : r^n * r^(N-n) = 1 := by rw [← pow_add, Nat.add_sub_of_le hn.le, hr.pow_eq_one]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · simp [u]
  intro j hj ne
  let a := r^j * r^(N-n)
  have neq : a ≠ 1 := by
    intro eq
    apply ne
    apply hr.pow_inj (Finset.mem_range.mp hj) hn
    calc
      r^j = a * r^n := by simp [a, mul_assoc, mul_comm (r^(N-n)), u]
      _ = r^n := by rw [eq, one_mul]
  have po (i) : (r^i)^N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hr.pow_eq_one, one_pow]
  have g := geom_sum_mul a N
  have : a^N = 1 := by rw [show a = _ from rfl, mul_pow, po, po, mul_one]
  rw [this, sub_self] at g
  rw [(mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr neq), mul_zero]

lemma fourier_control [IsDomain A] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    [IsUltrametricDist A] {X : Type} {z : Row X A}
    (roots : ∀ N : ℕ, N ≠ 0 → Nat.Coprime p N →
      ∃ r, IsPrimitiveRoot r N ∧ ∀ i : ℕ, ‖r^i‖ ≤ 1 ∧ r^i ∈ Set.range z) :
    Control z := by
  intro P n
  let M := max n P.natDegree
  let N := p * M + 1
  have hi : M < N :=
    Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (Fact.out (p := p.Prime)).pos)
  have co : Nat.Coprime p N := by rw [Nat.coprime_mul_left_add_right]; simp
  obtain ⟨r, hr, rang⟩ := roots N (by omega) co
  have eq : ‖P.coeff n * (N : A)‖ = ‖P.coeff n‖ := by
    rw [mul_comm, ← map_natCast (algebraMap ℚ_[p] A), ← Algebra.smul_def, norm_smul,
      Padic.norm_natCast_eq_one_iff.mpr co, one_mul]
  rw [← eq, ← fourier P (lt_of_le_of_lt (le_max_right ..) hi)
    (lt_of_le_of_lt (le_max_left ..) hi) hr]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  apply (norm_mul_le ..).trans
  rw [← pow_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (rang _).1).trans
  obtain ⟨x, hx⟩ := (rang i).2
  rw [← hx]
  change ‖aeval (Row.eval x z) P‖ ≤ _
  rw [aeval_algHom_apply]
  exact Row.le ..

end Fourier

open NearDisc
variable {p : ℕ} [Fact p.Prime]

lemma coord_control : Control (coord p) := by
  apply fourier_control p
  intro N hn _
  have : NeZero N := ⟨hn⟩
  obtain ⟨r, hr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cp p) N
  have hr1 : ‖r‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg r) zero_le_one hn).mp (by rw [← norm_pow, hr.pow_eq_one,
      norm_one, one_pow])
  refine ⟨r, hr, fun i => ?_⟩
  have b : ‖r ^ i‖ ≤ 1 := by rw [norm_pow, hr1, one_pow]
  exact ⟨b, ⟨r ^ i, b⟩, rfl⟩

lemma norm_reading (f : Series p) : ‖reading f‖ = ‖f‖ := by
  refine le_antisymm (Row.bound' (fun x => norm_eval x f)) ?_
  induction f using TateAlg.denseRange_ofPolynomial.induction_on with
  | hp => exact isClosed_le continuous_norm (continuous_reading p).norm
  | ih P =>
    have h : reading (TateAlg.ofPolynomial P) = aeval (coord p) P := by
      suffices reading.comp TateAlg.ofPolynomial = aeval (coord p) by
        exact DFunLike.congr_fun this P
      ext
      simp
    rw [h, TateAlg.norm_le_iff_one]
    intro i
    rw [TateAlg.coeffOne_ofPolynomial]
    exact coord_control P i

lemma reading_isometry : Isometry (reading (p := p)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_reading

lemma exists_reading {f} (hf : f ∈ analytic p) : ∃ a, reading a = f := by
  change f ∈ reading.range
  exact analytic_induction hf
    reading_isometry.isClosedEmbedding.isClosed_range
    reading.range.algebraMap_mem ⟨_, reading_X⟩
    (fun _ _ => reading.range.add_mem) (fun _ _ => reading.range.mul_mem)

end OAI.NumberTheory.Langlands.Near
