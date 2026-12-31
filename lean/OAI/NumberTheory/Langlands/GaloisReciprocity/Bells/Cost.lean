module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Steps

/-! # An estimate admitting mixtures -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

variable {u v : ℝ → ℝ} {c : ℝ}

lemma gentle_const (c) : Gentle (fun _ => c) where
  continuous := continuous_const
  growth := ⟨|c|, fun t => le_mul_of_one_le_right (abs_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg t))⟩

lemma Gentle.add (hu : Gentle u) (hv : Gentle v) : Gentle (fun t => u t + v t) where
  continuous := hu.continuous.add hv.continuous
  growth := by
    obtain ⟨c,hc⟩ := hu.growth
    obtain ⟨d,hd⟩ := hv.growth
    use c+d
    intro t
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (hc t) (hd t))

lemma Gentle.const_mul (hu : Gentle u) (c) : Gentle (fun t => c * u t) where
  continuous := hu.continuous.const_mul _
  growth := by
    obtain ⟨d,hd⟩ := hu.growth
    use |c| * d
    intro t
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd t) (abs_nonneg _)

lemma Gentle.div_const (hu : Gentle u) (c) : Gentle (fun t => u t / c) := by
  simp_rw [div_eq_inv_mul]
  exact hu.const_mul _

lemma gentle_sum {I : Type} (s : Finset I) {f : I → ℝ → ℝ} (h : ∀ i, Gentle (f i)) :
    Gentle (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gentle_const 0
  | insert i s hi ih => simpa [hi] using (h i).add ih

structure Estimate (target u : ℝ → ℝ) : Prop where
  gentle : Gentle u
  upper : Gentle target
  bound (t) : u t ≤ target t

lemma estimate_mix {I : Type} [Fintype I] {target : ℝ → ℝ} {f : I → ℝ → ℝ}
    (h : ∀ i, Estimate target (f i))
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (e : ∑ i, x i = 1) :
    Estimate target (fun t => ∑ i, x i * f i t) where
  gentle := gentle_sum _ fun i => (h i).gentle.const_mul _
  upper := by
    cases isEmpty_or_nonempty I
    · simp at e
    · exact (h Classical.ofNonempty).upper
  bound t := calc
    _ ≤ ∑ i, x i * target t :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).bound t) (hx i)
    _ = target t := by rw [← Finset.sum_mul, e, one_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
