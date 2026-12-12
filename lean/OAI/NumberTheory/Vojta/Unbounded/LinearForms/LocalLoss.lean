module

public import OAI.NumberTheory.ABC.HeightBounds

/-!
# Local terms for the linear forms estimate

With the absolute value convention extending the usual absolute values
of ℚ (so local contributions need local-degree weights).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Fintype (card)

variable {K α γ : Type} [Field K] [NumberField K]

/-- Local term λ. Nonnegative for a finite tuple with nonzero entries. -/
@[expose] def lam (a : γ → K) (v : Place K) (i : γ) : ℝ :=
  Real.log (v.abvMax a) - Real.log (v.abv (a i))

section
variable [Finite γ]

lemma hasMean_lam (a : γ → K) (i : γ) :
    HasMean (fun v => lam a v i) (projectiveHeight a) := by
  simpa only [sub_zero, lam, abv_place] using
    (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)).sub (hasMean_log (a i))

lemma lam_nonneg {a : γ → K} (ha : ∀ i, a i ≠ 0) (v : Place K) (i : γ) :
    0 ≤ lam a v i :=
  sub_nonneg.mpr <| Real.log_le_log (v.abv.pos (ha i)) (v.le_abvMax (Set.finite_range a) i)

open Filter in
lemma light_lam (a : γ → K) (sel : Place K → γ) :
    Light (fun v => lam a v (sel v)) :=
  light_iff_eventually.mpr <|
    (eventually_all.mpr fun i => (hasMean_lam a i).light.eventually).mono fun v h => h (sel v)

lemma light_sum_lam [Fintype α] (a : γ → K) (sel : Place K → α → γ) :
    Light (fun v => ∑ i, lam a v (sel v i)) :=
  light_sum (f := fun i v => lam a v (sel v i)) fun i _ =>
    light_lam a (fun v => sel v i)

end

lemma hasMean_sum_lam [Fintype γ] (a : γ → K) :
    HasMean (fun v => ∑ i, lam a v i) (card γ * projectiveHeight a) := by
  simpa using hasMean_sum (s := Finset.univ) (fun i _ => hasMean_lam a i)

lemma mean_sum_lam_le [Fintype γ] [Fintype α] {a : γ → K} (ha : ∀ i, a i ≠ 0)
    (sel : Place K → α → γ) :
    mean (fun v => ∑ i, lam a v (sel v i)) ≤
      card α * card γ * projectiveHeight a := by
  rw [mul_assoc]
  apply (light_sum_lam a sel).hasMean.le ((hasMean_sum_lam a).const_mul _)
  intro v
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => Finset.single_le_sum
    (f := lam a v) (fun i _ => lam_nonneg ha v i) (Finset.mem_univ _)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
