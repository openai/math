module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Sampler
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Polygon
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Harmonic

/-!
# Small-order ratio cost

Average untruncated degree around the primitive roots of order n.
Principal arguments are indexed by signed coprime integers; use
Harmonic.bound on both sides.
-/

@[expose] public section

noncomputable section

open Function Filter Finset
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


namespace SmallRoots
open Sampler Real

private def phase (z : Circle) :=
  if 0 < (z:ℂ).arg then (z:ℂ).arg else (z:ℂ).arg + 2*π

private theorem range (z : Circle) :
    0 < phase z ∧ phase z ≤ 2*π := by
  unfold phase
  split <;> constructor <;>
    linarith [Complex.neg_pi_lt_arg (z:ℂ),Complex.arg_le_pi (z:ℂ)]

private theorem exp (z : Circle) : Circle.exp (phase z) = z := by
  unfold phase
  split
  · exact Circle.exp_arg _
  rw [Circle.exp_add,Circle.exp_two_pi,mul_one,Circle.exp_arg]

private theorem cover (z : Circle) :
    (degree z : ℝ) ≤ π / phase z + π / phase z⁻¹ + 1 := by
  refine (degree_le z).trans (add_le_add_left ?_ _)
  have nn (w) : 0 ≤ π / phase w := (div_pos pi_pos (range w).1).le
  unfold angle
  rcases lt_trichotomy 0 (z:ℂ).arg with h|h|h
  · refine (le_of_eq ?_).trans (le_add_of_nonneg_right (nn _))
    rw [abs_of_pos h, phase, ite_eq_left h]
  · rw [← h,abs_zero,div_zero]; exact add_nonneg (nn _) (nn _)
  refine (le_of_eq ?_).trans (le_add_of_nonneg_left (nn _))
  rw [abs_of_neg h, phase,Circle.coe_inv,Complex.arg_inv,ite_eq_right ((h.trans pi_pos).ne),
    ite_eq_left (by linarith)]

variable {n : ℕ}

private theorem many (w : Circle) (k : ℕ) : Circle.exp (k * phase w) = w ^ k := by
  rw [← nsmul_eq_mul,Circle.exp_nsmul,exp]


private theorem label (hn : 0 < n) (z : Circle) (o : orderOf z = n) :
    ∃ a : ℕ, 0 < a ∧ a ≤ n ∧ a.Coprime n ∧
      (n : ℝ) * phase z = a * (2*π) := by
  have e : Circle.exp ((n:ℝ) * phase z) = 1 := by rw [many,← o,pow_orderOf_eq_one]
  obtain ⟨b,hb⟩ := Circle.exp_eq_one.mp e
  have bp : 0 < b := by
    have : (0:ℝ) < b := pos_of_mul_pos_left
      (hb ▸ mul_pos (by positivity) (range z).1) (by positivity)
    exact_mod_cast this
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, b = a := ⟨_,(Int.toNat_of_nonneg bp.le).symm⟩
  push_cast at hb
  refine ⟨a,by omega, ?_, Nat.coprime_of_dvd ?_,hb⟩
  · have : (a:ℝ) ≤ n := (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<2*π)).mp (by
      rw [← hb]; gcongr; exact (range z).2)
    exact_mod_cast this
  · rintro p hp ⟨k,rfl⟩ ⟨m,rfl⟩
    have mp : 0 < m := Nat.pos_of_mul_pos_left hn
    have lt : m < p*m := lt_mul_of_one_lt_left mp hp.one_lt
    push_cast at hb
    simp only [mul_assoc] at hb
    have sm : (m : ℝ)*phase z = k*(2*π) :=
      mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) hb
    apply Nat.not_dvd_of_pos_of_lt mp lt
    rw [← o,orderOf_dvd_iff_pow_eq_one,← many,sm]
    simp


private theorem cost [NeZero n] (w : UnitsAt n → Circle) (inj : Injective w)
    (o : ∀ u, orderOf (w u) = n) :
    𝔼 u, π / phase (w u) ≤ 1 + 2*log n := by
  have hn := NeZero.pos n
  choose a pos top cop eq using fun u => label hn (w u) (o u)
  have ai : Injective a := by
    intro i j h
    apply inj
    have : phase (w i) = phase (w j) :=
      mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) (by rw [eq,eq,h])
    rw [← exp (w i),← exp (w j),this]
  have rewrite (u) : π / phase (w u) = (n:ℝ) / 2 * (a u : ℝ)⁻¹ := by
    have := (range (w u)).1
    have := pos u
    field_simp
    linarith [eq u]
  simp_rw [rewrite]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient,← mul_sum]
  calc
    _ = ((n:ℝ)/n.totient * ∑ u, (a u : ℝ)⁻¹)/2 := by ring
    _ ≤ _ := by linarith [Harmonic.bound hn a ai pos top cop]

theorem cost_bound [NeZero n] {z : Circle} (o : orderOf z = n) :
    𝔼 u : UnitsAt n, (degree (root z u) : ℝ) ≤ 3 + 4 * log n := by
  refine (expect_le_expect (fun u _ => cover _)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const]
  have fw := cost _ (inject o) (order o)
  have bw := cost (fun u => (root z u)⁻¹) (inv_injective.comp (inject o))
    (fun _ => by rw [orderOf_inv,order o])
  linarith

end SmallRoots

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
