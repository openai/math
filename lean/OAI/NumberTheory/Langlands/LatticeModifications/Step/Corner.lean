module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Rim

/-!
# Linearized panel agreement

Paper 4 (contact collars). The `rim` action compares upper
perturbations on both sides of a parabolic. Algebraic calculation
to use in the quotient through the tag and prescribed depth.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step
open Gauge (matrix)
open scoped Matrix

variable {n : ℕ} {E R : Type} [CommRing R] {s : Step n E}

lemma rimPart_zero_iff (m : MatFamily n E R) :
    s.rimPart m = 0 ↔ ∀ {e i j}, s.High e i → ¬s.High e j → m e i j = 0 := by
  constructor
  · intro h e i j hi hj
    cases s.factor_of_mixed hi hj
    exact congrFun h (⟨i,hi⟩,⟨j,hj⟩)
  · exact fun h => funext fun i => h i.1.prop i.2.prop

lemma Edge.rimPart_src (x : s.Edge (0:R)) : s.rimPart (matrix (Edge.src x)) = 0 :=
  funext fun i => x.rim_zero i.1.prop i.2.prop

lemma rimPart_mul_zero {a b : MatFamily n E R}
    (ha : s.rimPart a = 0) (hb : s.rimPart b = 0) : s.rimPart (a*b) = 0 := by
  rw [rimPart_zero_iff] at *
  intro e i j hi hj
  rw [Pi.mul_apply,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : s.High e k
  · rw [hb hk hj,mul_zero]
  rw [ha hi hk,zero_mul]

lemma Edge.cancel_right (x : s.Edge (0:R)) (m : MatFamily n E R) :
    s.rimPart (m * matrix (Edge.src x)) = 0 ↔ s.rimPart m = 0 := by
  refine ⟨fun h => ?_, fun h => rimPart_mul_zero h x.rimPart_src⟩
  simpa [mul_assoc] using rimPart_mul_zero h (x⁻¹).rimPart_src

lemma rimPart_one : s.rimPart (1 : MatFamily n E R) = 0 := by
  simpa using Edge.rimPart_src (1 : s.Edge (0:R))

lemma off_negate (v : s.UpperIdx → R) : s.off (-v) = - s.off v :=
  eq_neg_of_add_eq_zero_left (by rw [← off_add, neg_add_cancel, off_zero])

lemma off_scale (v : s.UpperIdx → R) (a : R) : s.off (a • v) = a • s.off v := by
  ext e i j; simp only [off, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply]
  split
  · rfl
  · rw [smul_zero]

lemma rimPart_add (u v : MatFamily n E R) : s.rimPart (u + v) = s.rimPart u + s.rimPart v := rfl

lemma rimPart_neg (u : MatFamily n E R) : s.rimPart (-u) = - s.rimPart u := rfl

lemma rimPart_scale (a : R) (u : MatFamily n E R) : s.rimPart (a • u) = a • s.rimPart u := rfl

lemma rimPart_perturbed (x : s.Edge (0:R)) (a : R) (ha : a * a = 0)
    (v w : s.UpperIdx → R) :
    s.rimPart (matrix ((s.upper (a • v))⁻¹ * Edge.src x * s.upper (a • w))) = 0 ↔
      a • v = a • (s.rim (Edge.src x) *ᵥ w) := by
  rw [← (x⁻¹).cancel_right, map_inv, map_mul, map_mul, ← s.upper_neg,
    matrix_upper, matrix_upper, off_negate, off_scale, off_scale]
  simp only [add_mul,mul_add,neg_mul,one_mul,mul_one]

  simp only [smul_mul_assoc, mul_smul_comm,smul_smul,ha,zero_smul]
  rw [mul_assoc (s.off v),Gauge.matrix_mul_matrix_inv,mul_one,zero_mul,neg_zero,add_zero]
  rw [rimPart_add,rimPart_add,rimPart_one,zero_add,rimPart_neg,rimPart_scale,rimPart_off,
    rimPart_scale,← rim_vec,neg_add_eq_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
