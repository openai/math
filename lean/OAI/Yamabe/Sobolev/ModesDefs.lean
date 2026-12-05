module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

namespace OAI

public section
noncomputable section
namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

@[expose] def frequencyWeight (s : ℝ) (n : ι → ℤ) : ℝ := (1 + ‖n‖) ^ s

variable {E : Type*} [NormedAddCommGroup E]

@[expose] def WeightedSquareSummable (s : ℝ) (f : (ι → ℤ) → E) : Prop :=
  Summable (fun n => (frequencyWeight s n * ‖f n‖) ^ 2)

@[ext] structure Modes (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] (s : ℝ) where
  coef : (ι → ℤ) → E
  mem : WeightedSquareSummable s coef

lemma frequencyWeight_pos (s : ℝ) (n : ι → ℤ) : 0 < frequencyWeight s n :=
  Real.rpow_pos_of_pos (by positivity) _

@[simp] lemma frequencyWeight_zero (n : ι → ℤ) : frequencyWeight 0 n = 1 := Real.rpow_zero _

@[simp] lemma frequencyWeight_zero_freq (s : ℝ) : frequencyWeight s (0 : ι → ℤ) = 1 := by simp [frequencyWeight]

lemma frequencyWeight_mono {s t : ℝ} (h : s ≤ t) (n : ι → ℤ) :
    frequencyWeight s n ≤ frequencyWeight t n :=
  Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg n)) h

lemma frequencyWeight_add (s t : ℝ) (n : ι → ℤ) : frequencyWeight
    (s + t) n = frequencyWeight s n * frequencyWeight t n :=
  Real.rpow_add (by positivity) _ _

lemma frequencyWeight_neg (s : ℝ) (n : ι → ℤ) : frequencyWeight (-s) n = (frequencyWeight s n)⁻¹ :=
  Real.rpow_neg (by positivity) _

@[simp] lemma frequencyWeight_neg_freq (s : ℝ) (n : ι → ℤ) : frequencyWeight s (-n) = frequencyWeight s n := by simp [frequencyWeight]

@[simp] lemma frequencyWeight_one (n : ι → ℤ) : frequencyWeight 1 n = 1 + ‖n‖ := Real.rpow_one _

lemma summable_frequencyWeight {s : ℝ} (hs : s < -(Fintype.card ι : ℝ)) :
    Summable (fun n : ι → ℤ => frequencyWeight s n) := by
  classical
  cases isEmpty_or_nonempty ι
  · let : Fintype (ι → ℤ) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  let r := s / (Fintype.card ι : ℝ)
  let g (j : ℤ) := (1 + ‖j‖) ^ r
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : r < -1 := (div_lt_iff₀ hd).mpr (by simpa)
  have hg : Summable g := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hr)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [g, add_comm] using h
  have gp (j : ℤ) : 0 ≤ g j := by unfold g; positivity
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' j, g j) (fun n => (frequencyWeight_pos s n).le) ?_
  intro u
  let t (i : ι) := u.image fun n => n i
  have sub : u ⊆ Fintype.piFinset t :=
    fun _ hn => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hn
  calc
    _ ≤ ∑ n ∈ u, ∏ i : ι, g (n i) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have e : frequencyWeight s n = ∏ _i : ι, (1 + ‖n‖) ^ r := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_mul_natCast (by positivity),
          div_mul_cancel₀ _ hd.ne']
        rfl
      rw [e]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (add_le_add le_rfl (norm_le_pi_norm n i)) (hr.le.trans (by norm_num)))
    _ ≤ ∑ n ∈ Fintype.piFinset t, ∏ i, g (n i) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Finset.prod_nonneg (fun _ _ => gp _))
    _ = ∏ i, ∑ j ∈ t i, g j := (Finset.prod_univ_sum t (fun _ => g)).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => gp _))
      (fun _ _ => hg.sum_le_tsum _ (fun _ _ => gp _))

end Yamabe.Sobolev

end

end

end OAI
