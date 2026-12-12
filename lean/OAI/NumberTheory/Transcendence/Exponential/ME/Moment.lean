module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Point
public import OAI.NumberTheory.Transcendence.Exponential.ME.Level
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Hecke tuple moments

The power sums (including mixed moments) are scaled values of level-one
modular forms with integral q-expansion:

* Homogeneity under scalar rescaling determines the weight.
* SL(2, ℤ)-invariance follows since slash permutes the tuples.
* The third tuple coordinate is a difference of two terms involving E₂,
  so is well behaved at infinity. Integrality follows since summing
  over b at fixed d kills fractional q powers and their root-of-unity
  phases together.

Thus all moments are integral polynomial expressions in scaled values
of E₄, E₆ and Δ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

section Shift

private lemma phase_sum {d m : ℕ} (hd : 0 < d) (hm : ¬ d ∣ m) (x : ℂ) :
    ∑ b : Fin d, qmap ((x + b.val) / d) ^ m = 0 := by
  let ζ := exp (ω / d)
  have he (b : ℕ) : qmap ((x + b) / d) ^ m = qmap (x/d) ^ m * (ζ ^ m) ^ b := by
    have h : ω * ((x + b) / d) = ω * (x/d) + b * (ω / d) := by ring
    rw [qmap_apply, qmap_apply, h, exp_add, exp_nat_mul, mul_pow, pow_right_comm]
  have hζ : IsPrimitiveRoot ζ d := isPrimitiveRoot_exp d hd.ne'
  have hz : ζ ^ m ≠ 1 := fun h => hm (hζ.dvd_of_pow_eq_one _ h)
  simp_rw [he]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun b => (ζ ^ m)^b),
    geom_sum_eq hz, pow_right_comm ζ, hζ.pow_eq_one, one_pow, sub_self, zero_div, mul_zero]

private lemma phase_pow {d : ℕ} (hd : 0 < d) (x : ℂ) (b : ℕ) :
    qmap ((x + b) / d) ^ d = qmap x := by
  have h : (d : ℂ) * (ω * ((x + b) / d)) = ω * x + b * (ω) := by
    rw [mul_left_comm, mul_div_cancel₀ _ (by exact_mod_cast hd.ne'), mul_add, mul_comm _ (b : ℂ)]
  rw [qmap_apply, qmap_apply, ← exp_nat_mul, h, exp_add, exp_nat_mul,
    exp_two_pi_mul_I, one_pow, mul_one]

/-- Summation formula for a fixed denominator d. -/
lemma sum_shift (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (z : ℂ)
    (c : ℕ → ℂ) (v : Fin d → ℂ)
    (h : ∀ b : Fin d, HasSum (fun m => c m * qmap ((a*z+b.val) / d) ^ m) (v b)) :
    HasSum (fun m => (if a ∣ m then (d : ℂ) * c (d * (m / a)) else 0) * qmap z ^ m)
      (∑ b, v b) := by
  have hi (s : ℕ) (hs : 0 < s) : Function.Injective (fun m => s * m) :=
    fun _ _ he => Nat.mul_left_cancel hs he
  have hnd (s m : ℕ) (hm : m ∉ Set.range (fun i => s * i)) : ¬ s ∣ m :=
    fun ⟨i, hi⟩ => hm ⟨i, hi.symm⟩
  have ht := hasSum_sum (s := Finset.univ) (fun b _ => h b)
  have ht' := ((hi d hd).hasSum_iff (by
    intro m hm
    rw [← Finset.mul_sum, phase_sum hd (hnd d m hm), mul_zero])).mpr ht
  apply ((hi a ha).hasSum_iff (by intro m hm; rw [ite_eq_right (hnd a m hm), zero_mul])).mp
  apply ht'.congr_fun
  intro m
  have he : qmap (a * z) = qmap z ^ a := by
    rw [qmap_apply, qmap_apply, mul_left_comm, exp_nat_mul]
  simp only [Function.comp_apply, pow_mul, phase_pow hd, he]
  rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ ha]
  simp [mul_assoc]

lemma QOver.shift {R : Subring ℂ} {f : ℍ → ℂ} (hf : QOver R f)
    {n : ℕ} (d : ↥n.divisors) :
    QOver R (fun z => ∑ b : Fin d.val, f (heckeZ (n := n) ⟨d, b⟩ z)) := by
  have hd : 0 < d.val := Nat.pos_of_mem_divisors d.property
  have ha : 0 < n / d.val := Hecke.a_pos (n := n) ⟨d, ⟨0, hd⟩⟩
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨_, ?_, fun z => sum_shift _ _ ha hd z c _ (fun b => ?_)⟩
  · intro m
    split
    · exact R.mul_mem (natCast_mem _ _) (hc _)
    · exact R.zero_mem
  · simpa only [coe_heckeZ] using! h (heckeZ (n := n) ⟨d, b⟩ z)

private lemma mixed_shift {R : Subring ℂ} {n : ℕ} (d : ↥n.divisors)
    {f g h : ℍ → ℂ} (hf : QOver R f) (hg : QOver R g) (hh : QOver R h) (k : ℕ) :
    QOver R (fun z => ∑ b : Fin d.val, f (heckeZ (n := n) ⟨d, b⟩ z) *
      (g (heckeZ (n := n) ⟨d, b⟩ z) - h z) ^ k) := by
  induction k generalizing f with
  | zero => simpa using hf.shift d
  | succ k ih =>
    convert (ih (hf.mul hg)).sub ((ih hf).mul hh) using 1
    ext z
    rw [Pi.sub_apply, Pi.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.mul_apply, pow_succ]
    ring

end Shift

namespace Point

/-- The tuple moment indexed by exponents m. -/
def moment (P : Point) (n : ℕ) (m : Fin 3 → ℕ) : ℂ :=
  ∑ h : Hecke n, ∏ i, (P.tup h i) ^ (m i)

def weight (m : Fin 3 → ℕ) : ℕ := 4 * m 0 + 6 * m 1 + 2 * m 2

lemma moment_invariant (P : Point) (n : ℕ) (m : Fin 3 → ℕ) (γ : SL(2, ℤ)) :
    (P.slash γ).moment n m = P.moment n m := by
  unfold moment
  simp_rw [slash_tup]
  exact Equiv.sum_comp (Hecke.perm n γ) (fun h => ∏ i, (P.tup h i) ^ (m i))

lemma moment_scale (P : Point) (n : ℕ) (m : Fin 3 → ℕ) (c : ℂ) :
    (P.rescale c).moment n m = c ^ weight m * P.moment n m := by
  rw [moment, moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Fin.prod_univ_three, tup_zero, tup_one, tup_two, rescale_step, rescale_A,
    rescale_B, rescale_C]
  rw [mul_left_comm (n : ℂ) (c ^ 2), ← mul_sub]
  simp only [mul_pow, weight, pow_add, pow_mul]
  ring

def unscaled (z : ℍ) : Point := ⟨z, 1⟩

lemma scaled (P : Point) : (unscaled P.z).rescale P.s = P := by cases P; simp [rescale, unscaled]

def momentFn (n : ℕ) (m : Fin 3 → ℕ) (z : ℍ) := (unscaled z).moment n m

variable (n : ℕ) (m : Fin 3 → ℕ)

lemma moment_eq (P : Point) :
    P.moment n m = P.s ^ weight m * momentFn n m P.z := by
  rw [momentFn, ← moment_scale, scaled]

lemma moment_slash (γ : SL(2, ℤ)) :
    momentFn n m ∣[(weight m : ℤ)] γ = momentFn n m := by
  rw [slash_eq_iff]
  intro z
  let P : Point := ⟨z, denom γ z⟩
  have he : unscaled (γ • z) = P.slash γ :=
    Point.ext (by rw [slash_z]; rfl) (by rw [slash_s]; exact (div_self (denom_ne_zero γ z)).symm)
  rw [momentFn, he, moment_invariant, zpow_natCast]
  exact P.moment_eq n m

lemma moment_qOver (R : Subring ℂ) : QOver R (momentFn n m) := by
  unfold momentFn moment
  simp_rw [Fintype.sum_sigma]
  rw [← Finset.sum_fn]
  refine QOver.sum _ _ fun d => ?_
  let a : ℂ := (n / d.val : ℕ)
  have ha : a ∈ R := natCast_mem R _
  let f (z : ℍ) := (a ^ 4 * E₄ z) ^ (m 0) * (a ^ 6 * E₆ z) ^ (m 1)
  let g (z : ℍ) := a ^ 2 * E2 z
  let h (z : ℍ) := n * E2 z
  have hf : QOver R f := (((QOver.eisen4 R).smul (R.pow_mem ha 4)).pow _).mul
    (((QOver.eisen6 R).smul (R.pow_mem ha 6)).pow _)
  have hg : QOver R g := (QOver.eisen2 R).smul (R.pow_mem ha 2)
  have hh : QOver R h := (QOver.eisen2 R).smul (natCast_mem R n)

  simpa only [Fin.prod_univ_three, tup_zero, tup_one, tup_two_holo, A, B, step_z, step_s,
    unscaled, mul_one, one_pow, one_mul] using! mixed_shift d hf hg hh (m 2)

theorem moment_poly : LevelPoly ⊥ (weight m : ℤ) (momentFn n m) := by
  have h := moment_qOver n m ⊥
  exact level_poly (ofLogQ _ h.log (moment_slash n m)) h

end Point

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
