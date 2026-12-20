module

public import OAI.NumberTheory.RankCircuits.Ramp.Profile
public import OAI.NumberTheory.RankCircuits.Grid.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp


open NSA Growth ScaleSeq Igneous

namespace Profile

variable {I : Obj} [HIdx I] (p : Profile)

@[internal] def sum (x : I ⟶ᵢ ℝˢ) : ℝˢ := ★ᵢ[I][f:=p.sq](∑ i, f (x i))

theorem sum_nonneg (x : I ⟶ᵢ ℝˢ) : 0 ≤ p.sum x := by
  have h := p.nonneg
  standardize with h
  exact Finset.sum_nonneg (fun _ _ => h _)

@[simp] theorem sum_zero : p.sum (0 : I ⟶ᵢ ℝˢ) = 0 := by
  have h := p.sq_zero
  standardize with h
  simp [h]

@[simp] theorem sum_neg (x : I ⟶ᵢ ℝˢ) : p.sum (-x) = p.sum x := by
  have h := p.even
  standardize with h
  simp [h]

theorem sum_add {x y : I ⟶ᵢ ℝˢ} (h : ∀ i, x i = 0 ∨ y i = 0) :
    p.sum (x+y) = p.sum x + p.sum y := by
  have k := p.sq_zero
  standardize with h k
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases h i with e | e <;> simp [e,k]

theorem sum_single (i : I) (z : ℝˢ) : p.sum (hsingle i z) = p.sq z := by
  have k := p.sq_zero
  standardize with k
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h,k]
  · simp


theorem sum_upper (x : I ⟶ᵢ ℝˢ) : p.sum x ≤ p.speed2 * hvnorm x ^ 2 := by
  rw [hvnorm_sq]
  have h := p.upper
  standardize with h
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by simpa only [pow_two] using h (x i))

theorem sum_lower {x : I ⟶ᵢ ℝˢ} {m : ℝˢ} (h : ∀ i, |x i| ≤ m) :
    (p.speed2 - 10000*m^2/span^2) * hvnorm x ^ 2 ≤ p.sum x := by
  have k (i) : (p.speed2 - 10000*m^2/span^2) * (x i * x i) ≤ p.sq (x i) := by
    refine le_trans ?_ (p.lower _)
    cash only [h i, (m^2 - (x i)^2) * (x i)^2]
  rw [hvnorm_sq]
  standardize with k
  rw [dotProduct,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => k i)

theorem sum_quartic (x : I ⟶ᵢ ℝˢ) :
    p.speed2 * hvnorm x ^ 2 - 10000*hvnorm x ^ 4/span^2 ≤ p.sum x := by
  exact (le_of_eq (by ring) : _ ≤ _).trans (p.sum_lower (entry_le_hvnorm x))

theorem sum_le_sq (x : I ⟶ᵢ ℝˢ) : p.sum x ≤ hvnorm x ^ 2 := by
  cash [p.sum_upper x,p.speed_bound]

end Profile

end OAI.NumberTheory.RankCircuits.Ramp
