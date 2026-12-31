module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Transfer pieces at a desk when coefficients agree on one support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk

variable {ι : Type} {p q : Regalia ι} {P : Desk}
  {v : P.E} {x : ι → P.Poly}

def Cross (P : Desk) (p q : Regalia ι) (x : ι → P.Poly) (v : P.E) : Prop :=
  ∀ j ∈ (p.bridge q).support,
    P.ZeroOn [v] (MvPolynomial.aeval x ((p.bridge q).coeff j))

lemma Cross.front (h : P.Cross p q x v) (d) :
    P.ZeroOn [v] (p.normal x d - q.normal x d) := by
  rw [Regalia.bridge_sum]
  refine (P.nullIdeal [v]).sum_mem ?_
  intro j hj
  rw [mul_comm]
  exact (h j hj).mul _

private lemma back_aux {a : P.Poly} (ha : P.ZeroOn [v] a) (j : ℕ) :
    P.ZeroOn [] (a * 0^j - a * (P.deriv (P.v v))^j) := by
  match j with
  | 0 =>
      rw [pow_zero, pow_zero, sub_self]
      exact .zero _
  | j+1 =>
      rw [zero_pow j.succ_ne_zero, mul_zero, zero_sub, mul_comm, pow_succ', mul_assoc]
      exact ((ha.mul _).factor).neg

lemma Cross.back (h : P.Cross p q x v) :
    P.ZeroOn [] ((p.normal x 0 - p.normal x (P.deriv (P.v v))) -
                  (q.normal x 0 - q.normal x (P.deriv (P.v v)))) := by
  rw [sub_sub_sub_comm, Regalia.bridge_sum, Regalia.bridge_sum, ← Finset.sum_sub_distrib]
  exact (P.nullIdeal []).sum_mem (fun j hj => back_aux (h j hj) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Desk
