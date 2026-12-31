module

public import OAI.NumberTheory.Langlands.MGL.Ratios
public import OAI.NumberTheory.Langlands.HeightDefs
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Local diagonal inequalities for Whittaker series

We compare the operator size with our diagonal weight. We also bound diagonal
weight times determinant by a polynomial in simple ratios and last row height.
These translate into adèlic estimates via products.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL.TW
open scoped Matrix

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

theorem op_diag (a : Fin n → Kˣ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖(a i).val‖ ≤ c) :
    opSize (diag a).val ≤ c := by
  refine ciSup_le fun x => ?_
  by_cases hz : rowSize x = 0
  · rw [hz,div_zero]; exact hc
  have hx : 0 ≤ rowSize x := by unfold rowSize; split <;> positivity
  apply (div_le_iff₀ (lt_of_le_of_ne hx (Ne.symm hz))).mpr
  have he i : ‖(x ᵥ* (diag a).val) i‖ ≤ c * ‖x i‖ := by
    rw [val_diag,Matrix.vecMul_diagonal,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  unfold rowSize
  split
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i) _
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i => (he i).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) hc)

variable [LocalFld K]

theorem size_diag (a : Fin n → Kˣ) :
    groupSize (diag a) ^ absDegree K ≤ diagWeight a := by
  let c := diagWeight a ^ ((absDegree K : ℝ)⁻¹)
  have hc : 1 ≤ c := Real.one_le_rpow (one_le_diagWeight _) (by positivity)
  have hc0 := zero_le_one.trans hc
  have hp : c ^ absDegree K = diagWeight a := by
    have hd : (absDegree K : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos K).ne'
    rw [show c = _ from rfl, ← Real.rpow_mul_natCast (diagWeight_pos _).le,
      inv_mul_cancel₀ hd, Real.rpow_one]
  have h (b : Fin n → Kˣ) (he : diagWeight b = diagWeight a) :
      opSize (diag b).val ≤ c := by
    refine op_diag b hc0 fun i => ?_
    apply le_of_pow_le_pow_left₀ (absDegree_pos K).ne' hc0
    rw [hp,← he]
    simpa [uvol_eq_modulus,coe_modulus] using uvol_le_diagWeight b i
  rw [← hp]
  refine pow_le_pow_left₀ (zero_le_one.trans (one_le_groupSize _))
    (max_le hc (max_le (h a rfl) ?_)) _
  rw [← map_inv]
  exact h _ (diagWeight_inv _)

open scoped Classical

def penalty (n : ℕ) (K : Type) [NontriviallyNormedField K] : ℝ :=
  if IsArch K then n+1 else 1

omit [LocalFld K] in
theorem one_le_penalty : 1 ≤ penalty n K := by unfold penalty; split <;> simp

omit [LocalFld K] in
theorem row_le (x : Fin n → K) : rowSize x ≤ penalty n K * vecSize x := by
  have hx : 0 ≤ vecSize x := zero_le_one.trans (le_max_left ..)
  have h i : ‖x i‖ ≤ vecSize x :=
    (le_ciSup (f := fun j => ‖x j‖) (Finite.bddAbove_range _) i).trans (le_max_right ..)
  unfold rowSize penalty
  split
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : Fin n, vecSize x ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
      _ = n * vecSize x ^ 2 := by simp
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg hx).mpr h

theorem entry_le (a : Fin n → Kˣ) (k : MGL n K) (hk : k ∈ maxK n K) (i : Fin n) :
    uvol (a i) ≤ ratios a ^ n *
      (penalty n K * vecSize (lastRow (diag a * k))) ^ absDegree K := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let j := Fin.last n
    have h : ‖(a j).val‖ ≤ rowSize (lastRow (diag a * k)) := by
      rw [lastRow_mul, mem_maxK.mp hk]
      simpa [j] using norm_le_rowSize (lastRow (diag a)) j
    rw [← div_mul_cancel (a i) (a j),map_mul]
    refine mul_le_mul (le_ratios_pow a (Fin.le_last i)) ?_
      (uvol_pos _).le (pow_nonneg (ratios_pos _).le _)
    rw [uvol_eq_modulus,coe_modulus]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (row_le _)) _

theorem product_le (a : Fin n → Kˣ) (k : MGL n K) (hk : k ∈ maxK n K) :
    diagWeight a * detNorm (diag a) ≤
      (ratios a ^ n *
        (penalty n K * vecSize (lastRow (diag a * k))) ^ absDegree K) ^ (2*n) := by
  let B := ratios a ^ n *
    (penalty n K * vecSize (lastRow (diag a * k))) ^ absDegree K
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_ratios _))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_penalty (le_max_left ..)))
  change diagWeight a * uvol (det (diag a)) ≤ B ^ (2*n)
  rw [diagWeight,det_diag,map_prod, ← Finset.prod_mul_distrib]
  refine (Finset.prod_le_prod₀ ?_ (g := fun _ => B^2) ?_).trans (by simp [pow_mul])
  · intro i _
    exact mul_nonneg ((uvol_pos _).le.trans (le_max_left ..)) (uvol_pos _).le
  · intro i _
    rcases max_choice (uvol (a i)) ((uvol (a i))⁻¹) with e|e
    · rw [e,← pow_two]
      exact pow_le_pow_left₀ (uvol_pos _).le (entry_le a k hk i) _
    · rw [e,inv_mul_cancel₀ (uvol_pos _).ne']
      exact one_le_pow₀ hB

end OAI.NumberTheory.Langlands.MGL.TW
