module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Space

/-!
# Operations on ℚ-series of bounded denominator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.PSDenom

open PowerSeries

lemma zero : PSDenom 0 :=
  ⟨1, one_ne_zero, fun _ => by rw [map_zero, mul_zero]; exact isIntegral_zero⟩

variable {x y : PowerSeries ℚ}

lemma add (hx : PSDenom x) (hy : PSDenom y) : PSDenom (x + y) := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, g⟩ := hy
  refine ⟨a * b, mul_ne_zero ha hb, fun i => ?_⟩
  rw [Nat.cast_mul, map_add, mul_add, mul_assoc, mul_assoc, mul_left_comm (a : ℚ)]
  exact ((isIntegral_natCast b).mul (h i)).add ((isIntegral_natCast a).mul (g i))

lemma neg (hx : PSDenom x) : PSDenom (-x) := by
  obtain ⟨d, hd, h⟩ := hx
  exact ⟨d, hd, fun i => by rw [map_neg, mul_neg]; exact (h i).neg⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → PowerSeries ℚ}
    (h : ∀ i ∈ s, PSDenom (f i)) : PSDenom (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul (hx : PSDenom x) (hy : PSDenom y) : PSDenom (x * y) := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, g⟩ := hy
  refine ⟨a * b, mul_ne_zero ha hb, fun i => ?_⟩
  rw [Nat.cast_mul, coeff_mul, Finset.mul_sum]
  apply IsIntegral.sum
  intro kl _
  rw [mul_mul_mul_comm]
  exact (h kl.1).mul (g kl.2)

lemma polynomial (p : Polynomial ℚ) : PSDenom (p : PowerSeries ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add]
    exact hp.add hq
  | monomial n a =>
    refine ⟨a.den, a.den_ne_zero, fun i => ?_⟩
    rw [Polynomial.coeff_coe, Polynomial.coeff_monomial]
    split
    · rw [Rat.den_mul_eq_num]; exact isIntegral_intCast _
    · rw [mul_zero]; exact isIntegral_zero

end OAI.NumberTheory.Transcendence.MumfordTate.L.PSDenom

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open PowerSeries

/-- Evaluation at a complex point by summation. -/
def HasCuspSum (z : ℂ) (f : PowerSeries ℚ) (a : ℂ) : Prop :=
  HasSum (fun j => ((coeff j f : ℚ) : ℂ) * z ^ j) a

namespace HasCuspSum

variable {z : ℂ} {f g : PowerSeries ℚ} {a b : ℂ}

lemma zero : HasCuspSum z 0 0 := by simp [HasCuspSum]

lemma add (h : HasCuspSum z f a) (k : HasCuspSum z g b) :
    HasCuspSum z (f + g) (a + b) :=
  (HasSum.add h k).congr_fun fun j => by rw [map_add, Rat.cast_add, add_mul]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → PowerSeries ℚ} {a : ι → ℂ}
    (h : ∀ i ∈ s, HasCuspSum z (f i) (a i)) :
    HasCuspSum z (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma C_mul (h : HasCuspSum z f a) (c : ℚ) : HasCuspSum z (C c * f) ((c : ℂ) * a) :=
  (HasSum.mul_left (c : ℂ) h).congr_fun fun j => by
    rw [coeff_C_mul, Rat.cast_mul, mul_assoc]

lemma X_mul (h : HasCuspSum z f a) : HasCuspSum z (X * f) (z * a) := by
  let F j := ((coeff j (X * f) : ℚ) : ℂ) * z ^ j
  have H : HasSum (fun j => F (j + 1)) (z * a) := by
    refine (HasSum.mul_left z h).congr_fun fun j => ?_
    dsimp only [F]; rw [coeff_succ_X_mul, pow_succ', mul_left_comm]
  have h0 : F 0 = 0 := by dsimp only [F]; rw [coeff_zero_X_mul, Rat.cast_zero, zero_mul]
  rwa [hasSum_nat_add_iff, Finset.sum_range_one, h0, add_zero] at H

lemma polynomial_mul (h : HasCuspSum z f a) (p : Polynomial ℚ) :
    HasCuspSum z ((p : PowerSeries ℚ) * f) (p.eval₂ (algebraMap ℚ ℂ) z * a) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.coe_C, Polynomial.eval₂_C]
    exact h.C_mul c
  | add p q hp hq =>
    rw [Polynomial.coe_add, Polynomial.eval₂_add, add_mul, add_mul]
    exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, Polynomial.coe_mul, Polynomial.coe_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_assoc, mul_assoc]
    exact ih.X_mul

end HasCuspSum
end OAI.NumberTheory.Transcendence.MumfordTate.M
