module

public import Mathlib.Algebra.CharP.Algebra
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
public import OAI.ArithmeticGeometry.Langlands.Depth
public import OAI.NumberTheory.Langlands.UnitBall

/-!
# Field data for analytic readings and sampling

We generalize from the tilt of the completed algebraic closure to
a field with the needed numerical and topological properties. A compatible
system of elements of each rational (base-p) depth in the field is fixed.
Depth parameters of the wall API, unless specifically marked, are in
natural logarithm units (a change of scale from `OAI.ArithmeticGeometry.Langlands.Depth`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open ArithmeticGeometry.Langlands

/-- Field for classical points and arcs. -/
structure FieldOver (G : Ground) where
  K : Type
  [fld : NontriviallyNormedField K]
  [ultra : IsUltrametricDist K]
  [complete : CompleteSpace K]
  [algClosed : IsAlgClosed K]
  [sep : TopologicalSpace.SeparableSpace K]
  [alg : Algebra G.k K]
  approx (x : K) : ‖x‖ ≤ 1 → ∃ a : G.k, ‖x - algebraMap G.k K a‖ < 1
  value {x : K} : x ≠ 0 → ∃ q : ℚ, ‖x‖ = pRad G.p q
  scale : ℚ → K
  norm_scale (q : ℚ) : ‖scale q‖ = pRad G.p q
  scale_add (q r : ℚ) : scale (q + r) = scale q * scale r

namespace FieldOver

attribute [instance] fld ultra complete algClosed sep alg

variable {G : Ground} (F : FieldOver G)


instance : CharP F.K G.p := charP_of_injective_algebraMap (algebraMap G.k F.K).injective G.p

lemma scale_ne_zero (q : ℚ) : F.scale q ≠ 0 :=
  norm_ne_zero_iff.mp <| by rw [F.norm_scale]; exact (pRad_pos ..).ne'

@[simp]
lemma scale_zero : F.scale 0 = 1 := by
  apply mul_right_cancel₀ (F.scale_ne_zero 0)
  rw [← scale_add, add_zero, one_mul]

lemma norm_constant {a : G.k} (ha : a ≠ 0) : ‖algebraMap G.k F.K a‖ = 1 := by
  obtain ⟨i, hi, hp⟩ := G.periodic a
  let x := ‖algebraMap G.k F.K a‖
  have hx : 0 < x := norm_pos_iff.mpr ((map_ne_zero _).mpr ha)
  have hp' : 1 < G.p ^ i := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) hi.ne'
  apply (pow_left_inj₀ hx.le zero_le_one (Nat.sub_ne_zero_of_lt hp')).mp
  rw [one_pow]
  apply mul_right_cancel₀ hx.ne'
  change x ^ _ * x = 1 * x
  rw [← pow_succ, Nat.sub_add_cancel hp'.le, one_mul]
  dsimp [x]
  rw [← norm_pow, ← map_pow, hp]

lemma norm_constant_le (a : G.k) : ‖algebraMap G.k F.K a‖ ≤ 1 := by
  obtain rfl | h := eq_or_ne a 0
  · rw [map_zero, norm_zero]; exact zero_le_one
  · exact (F.norm_constant h).le

instance : Algebra G.k (unitBall F.K) :=
  ((algebraMap G.k F.K).codRestrict (unitBall F.K) F.norm_constant_le).toAlgebra


instance : IsScalarTower G.k (unitBall F.K) F.K := .of_algebraMap_eq' rfl

open IsUltrametricDist

lemma approx_unique (x : F.K) {a b : G.k} (ha : ‖x - algebraMap G.k F.K a‖ < 1)
    (hb : ‖x - algebraMap G.k F.K b‖ < 1) : a = b := by
  by_contra h
  apply not_lt_of_ge (F.norm_constant (sub_ne_zero.mpr h)).ge
  rw [map_sub, ← sub_sub_sub_cancel_left _ _ x]
  rw [sub_eq_add_neg]
  exact (norm_add_le_max ..).trans_lt (max_lt hb (by rwa [norm_neg]))

def residueFn (x : unitBall F.K) := (F.approx x x.2).choose

lemma residueFn_spec (x : unitBall F.K) :
    ‖x.1 - algebraMap G.k F.K (F.residueFn x)‖ < 1 :=
  (F.approx x x.2).choose_spec

lemma residueFn_eq (x : unitBall F.K) {a} (ha : ‖x.1 - algebraMap G.k F.K a‖ < 1) :
    F.residueFn x = a :=
  F.approx_unique _ (F.residueFn_spec x) ha


/-- Specialization to residue. -/
def residue : unitBall F.K →ₐ[G.k] G.k where
  toFun := F.residueFn
  map_zero' := F.residueFn_eq _ (by simp)
  map_one' := F.residueFn_eq _ (by simp)
  map_add' x y := F.residueFn_eq _ (by
    change ‖x.1 + y.1 - _‖ < _
    rw [map_add, add_sub_add_comm]
    exact (norm_add_le_max ..).trans_lt (max_lt (F.residueFn_spec x) (F.residueFn_spec y)))
  map_mul' x y := F.residueFn_eq _ (by
    change ‖x.1 * y.1 - _‖ < _
    rw [map_mul, ← sub_add_sub_cancel _ (x.1 * algebraMap G.k F.K (F.residueFn y)), ← mul_sub, ← sub_mul]
    apply (norm_add_le_max ..).trans_lt
    rw [norm_mul, norm_mul]
    exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) x.2).trans_lt (F.residueFn_spec y))
      ((mul_le_of_le_one_right (norm_nonneg _) (F.norm_constant_le _)).trans_lt (F.residueFn_spec x)))
  commutes' a := F.residueFn_eq _ (by
    change ‖algebraMap G.k F.K a - algebraMap G.k F.K a‖ < _
    rw [sub_self, norm_zero]; exact zero_lt_one)

lemma residue_eq {x : unitBall F.K} {a : G.k} :
    F.residue x = a ↔ ‖x.1 - algebraMap G.k F.K a‖ < 1 :=
  ⟨fun h => h ▸ F.residueFn_spec x, F.residueFn_eq x⟩

lemma residue_eq_zero {x : unitBall F.K} : F.residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_eq, map_zero, sub_zero]
  rfl

end FieldOver

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
