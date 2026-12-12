module

public import OAI.NumberTheory.Vojta.Geometry.Arc.LogCanonicalTensors
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Field

/-!
# Tensor evaluation in extension fields

Independence from the frame used.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

lemma deriv_sum_apply {I : Type*} (s : Finset I) (d : I → Derivation k F F) (x : F) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

lemma dlog_repr (v : α) (d : Derivation k F F) (i : Fin S.r) :
    (S.e v).repr d i = d (S.y v i) / S.y v i := by
  conv_rhs => rw [← (S.e v).sum_repr d, deriv_sum_apply, Finset.sum_div]
  simp [Derivation.smul_apply, mul_div_assoc, S.dlog_y]

lemma dlog_eval (v : α) (d : Derivation k F F) (z : F) :
    d z / z = ∑ i, (S.e v i z / z) * (d (S.y v i) / S.y v i) := by
  conv_lhs => rw [← (S.e v).sum_repr d, deriv_sum_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Derivation.smul_apply, smul_eq_mul, S.dlog_repr, mul_div_assoc, mul_comm]

variable {E : Type*} [Field E] [Algebra k E] (φ : F →ₐ[k] E)

lemma chain (v : α) (d : Derivation k E E) (z : F) :
    d (φ z) / φ z = ∑ i, φ (S.e v i z / z) * (d (φ (S.y v i)) / φ (S.y v i)) := by
  let := φ.toRingHom.toAlgebra
  let : IsScalarTower k F E := .of_algebraMap_eq (fun a => (φ.commutes a).symm)
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff F]
  intro L
  let d' := LinearMap.compDer L (d.compAlgebraMap F)
  have lm (a : F) (x : E) : L (φ a * x) = a * L x := L.map_smul a x
  have ld (a : F) : L (d (φ a) / φ a) = d' a / a := by
    rw [div_eq_inv_mul, ← map_inv₀, lm, div_eq_inv_mul]
    rfl
  rw [map_sub, sub_eq_zero, map_sum, ld, S.dlog_eval v]
  exact Finset.sum_congr rfl fun i _ => by rw [lm, ld]

lemma expand (v : α) (d : Fin S.d → Derivation k F F) :
    S.t d = ∑ i : Fin S.d → Fin S.r, (∏ j, d j (S.y v (i j)) / S.y v (i j)) *
      S.t (fun j => S.e v (i j)) := by
  conv_lhs => rw [show d = fun j => _ from funext fun j => ((S.e v).sum_repr (d j)).symm]
  rw [S.t.map_sum]
  simp_rw [S.t.map_smul_univ, smul_eq_mul, S.dlog_repr]

def eval (d : Fin S.d → Derivation k E E) (v : α) : E :=
  ∑ i : Fin S.d → Fin S.r, (∏ j, d j (φ (S.y v (i j))) / φ (S.y v (i j))) *
    φ (S.t (fun j => S.e v (i j)))

lemma eval_eq (d : Fin S.d → Derivation k E E) (v w : α) :
    S.eval φ d v = S.eval φ d w := by
  unfold eval
  -- expand the LHS input coefficients in w, RHS tensor entries in v
  conv_lhs =>
    arg 2; ext i; arg 1; arg 2; ext j; rw [S.chain φ w]
  conv_rhs =>
    arg 2; ext i; arg 2; rw [S.expand v]
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum,
    map_sum, map_prod, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm _ (∏ l, d l _ / _), mul_assoc]

lemma eval_mem (d : Fin S.d → Derivation k E E) (v : α)
    (R : ValuationSubring E) (h : ∀ z : F, z ∈ S.O v → φ z ∈ R)
    (hd : ∀ j i, d j (φ (S.y v i)) / φ (S.y v i) ∈ R) :
    S.eval φ d v / (φ (S.h v)) ^ S.N ∈ R := by
  rw [eval, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, div_eq_inv_mul, ← map_pow, ← map_inv₀, ← map_mul]
  exact mul_mem (prod_mem fun j _ => hd j _) (h _ (S.t_cost v i))

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
