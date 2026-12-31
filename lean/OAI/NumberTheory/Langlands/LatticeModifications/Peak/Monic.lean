module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mount.Ramp
public import OAI.NumberTheory.Langlands.AG.Tangent.Polynomial

/-!
# Tangent monic certificate in the desk

Peak chamber ingredient. Panel polynomials use jump charges which
can be billed directly to the chosen horizontal width basis.
One extra aperture factor, so order d+1, d the sum of panel ranks.
The budget μ will give uniform constants (Drop, Key).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Supply Wall Lab

variable {R : Roster} {S : Shape R} {F G : Face} (m : Mount S F)

/-- Width direction of one unit of aperture with no horizontal
contribution in either slot. -/
def Mount.xi : Wing F → ℝ := m.nominal (0,1)

/-- Differential label of a width. -/
def Mount.op (v : Wing F → ℝ) : m.Q.desk.Poly := m.Q.desk.deriv (m.Q.hor v)

/-- Tangent monic certificate, in normalized form.

* `d` tangent dimension, sum of ranks
* `H` horizontal direction (X axis)
* `μ` width budget per unit H for each panel's normalized charge
-/
def Mount.Monic (d : ℕ) (H : G → ℚ) (μ : ℝ) : Prop :=
  ∃ (I : Type) (s : Finset I) (r : I → ℕ) (x : I → G → ℝ),
    ∑ i ∈ s, r i = d ∧
    (∀ i ∈ s, ∀ c, |x i c| ≤ μ * H c) ∧
    m.Q.desk.ZeroOn [m.Q.desk.top]
      (m.op m.xi * ∏ i ∈ s, AG.Tangent.poly (r i) (m.op (m.inlet G (x i))) (m.op m.xi))

lemma panel_mul {A : Type*} [CommSemiring A] (a : A) (r : ℕ) (x y : A) :
    AG.Tangent.poly r (a * x) (a * y) = a ^ r * AG.Tangent.poly r x y := by
  unfold AG.Tangent.poly
  rw [← mul_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

lemma Mount.op_smul (a : ℝ) (v) : m.op (a • v) = a • m.op v := by
  unfold op Desk.deriv
  rw [map_smul,map_smul,LinearMap.map_smul_of_tower]

/-- It suffices to know an unnormalized panel certificate (with
positive coefficients ν). -/
theorem Mount.monic_of {d μ} {H : G → ℚ} {I : Type}
    (s : Finset I) (r : I → ℕ) (x : I → G → ℝ) (ν : I → ℝ)
    (rank : ∑ i ∈ s, r i = d)
    (pos : ∀ i ∈ s, 0 < ν i)
    (bound : ∀ i ∈ s, ∀ c, |x i c| ≤ ν i * (μ * H c))
    (zero : m.Q.desk.ZeroOn [m.Q.desk.top] (m.op m.xi *
      ∏ i ∈ s, AG.Tangent.poly (r i) (m.op (m.inlet G (x i))) (m.op (ν i • m.xi)))) :
    m.Monic d H μ := by
  refine ⟨I,s,r,fun i => (ν i)⁻¹ • x i,rank,?_,?_⟩
  · intro i hi c
    dsimp only
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (pos i hi)),
      inv_mul_le_iff₀ (pos i hi)]
    exact bound i hi c
  suffices eq :
      ∀ i ∈ s,
        AG.Tangent.poly (r i) (m.op (m.inlet G ((ν i)⁻¹ • x i))) (m.op m.xi) =
        (algebraMap ℝ m.Q.desk.Poly (ν i)⁻¹)^r i *
          AG.Tangent.poly (r i) (m.op (m.inlet G (x i))) (m.op (ν i • m.xi)) by
    rw [Finset.prod_congr rfl eq,Finset.prod_mul_distrib,mul_left_comm]
    exact zero.mul _
  intro i hi
  rw [← panel_mul,← Algebra.smul_def,← Algebra.smul_def,map_smul,← op_smul,
    ← op_smul,inv_smul_smul₀ (pos i hi).ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
