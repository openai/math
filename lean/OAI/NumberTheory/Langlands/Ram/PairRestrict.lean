module

public import OAI.NumberTheory.Langlands.Ram.PairGenerator
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.Ram.ContactSum
import OAI.NumberTheory.Langlands.DerivativeDifferent
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Contact distribution law

In a tower K ≤ L ≤ M, fix one K-embedding f of M into an algebraically
closed extension N of L. The contact of f|L with the
algebra map (the given embedding) equals the sum of contacts of f with
all L-embeddings of M.

Proof via a monogenic generator θ over K. Let P be its minimal polynomial
over L. Then the sum of contacts is the depth of P(fθ). By differencing
coefficients with f(P), this depth is at least the required contact.
Conversely, write y integral of L as Q(θ) over K. Over L, Q reduces
to y modulo P. Thus P(fθ) divides Q(fθ)-y = f(y)-y for every such y,
giving the reverse inequality.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Analysis.Langlands

open Polynomial

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

variable {K}
variable {M : Type} [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra K M] [NormSMulClass K M]
  [Algebra L M] [NormSMulClass L M] [IsScalarTower K L M]
variable {N : Type} [NormedField N] [IsUltrametricDist N]
  [Algebra K N] [NormSMulClass K N]

/-- Restriction of an embedding. -/
abbrev embRestr (f : M →ₐ[K] N) : L →ₐ[K] N := f.comp (IsScalarTower.toAlgHom K L M)

variable (M) in
/-- Lifts of an embedding. -/
abbrev Fiber (i : L →ₐ[K] N) := {g : M →ₐ[K] N // embRestr L g = i}

section

variable [Algebra L N] [NormSMulClass L N] [IsScalarTower K L N]

private lemma coeffs (f : M →ₐ[K] N) (x : integers M) (P : Polynomial (integers L)) :
    pair K (embRestr L f) (algebraMap L N) ≤
      depth K ((embInt f (aeval x P) - aeval (embInt f x) P : integers N) : N) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact pair_le_emb K (embRestr L f) (IsScalarTower.toAlgHom ..) a
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact (le_min hp hq).trans (min_le_depth_add K _ _)
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul (aeval (embInt f x)),
      aeval_X, aeval_X, ← sub_mul]
    exact h.trans (depth_le_of_dvd K (dvd_mul_right _ _))

private lemma eval_dvd (f : M →ₐ[K] N) {x : integers M} (hx : IntegralGen K x)
    (y : integers L) :
    aeval (embInt f x) (minpoly (integers L) x) ∣
      embInt f (algebraMap (integers L) (integers M) y) -
        algebraMap (integers L) (integers N) y := by
  obtain ⟨Q, hQ⟩ := hx.exists_polynomial (algebraMap (integers L) (integers M) y)
  have hd : minpoly (integers L) x ∣ Q.map (algebraMap _ _) - C y := by
    apply minpoly.isIntegrallyClosed_dvd (integers.integral _ _ x)
    rw [map_sub, aeval_map_algebraMap, aeval_C, hQ, sub_self]
  have h := _root_.map_dvd (aeval (embInt f x)) hd
  rwa [map_sub, aeval_map_algebraMap, aeval_C, aeval_algHom_apply (R := integers K), hQ] at h

lemma pair_restrict_eval (f : M →ₐ[K] N) {x : integers M} (hx : IntegralGen K x) :
    pair K (embRestr L f) (algebraMap L N) =
      depth K (aeval (f x) (minpoly L (x : M))) := by
  rw [← integers.map_minpoly, aeval_map_algebraMap]
  change _ = depth K
    (aeval (algebraMap (integers N) N (embInt f x)) (minpoly (integers L) x))
  rw [aeval_algebraMap_apply]
  apply le_antisymm
  · have h := coeffs L f x (minpoly (integers L) x)
    rw [minpoly.aeval, map_zero, zero_sub] at h
    rw [← depth_neg]
    exact h
  · exact le_pair K fun y => depth_le_of_dvd K (eval_dvd L f hx y)

theorem pair_restrict [IsAlgClosed N] [FiniteDimensional L M] (f : M →ₐ[K] N) :
    pair K (embRestr L f) (algebraMap L N) = ∑ g : M →ₐ[L] N, pair K f g := by
  obtain ⟨x, hx⟩ := exists_integralGen K M
  have hf := minpoly_factor (fun g : M →ₐ[L] N => g) Function.injective_id
    (by rw [Nat.card_eq_fintype_card, AlgHom.card]) (hx.tower L)
  rw [pair_restrict_eval L f hx, ← eval_map_algebraMap, hf, eval_prod, depth_prod]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [eval_sub, eval_X, eval_C]
  exact (pair_gen K f (g.restrictScalars K) hx).symm

variable (K M N) in
/-- L-homomorphisms are lifts of the given embedding of L. -/
@[expose] def fiberEquiv :
    (M →ₐ[L] N) ≃ Fiber L M (IsScalarTower.toAlgHom K L N) where
  toFun g := ⟨g.restrictScalars K, AlgHom.ext fun x => g.commutes x⟩
  invFun g := {
    g.val with
    commutes' x := by
      have h := DFunLike.congr_fun g.prop x
      exact h }
  left_inv _ := rfl
  right_inv _ := rfl

end

variable [IsAlgClosed N]

theorem pair_fiber (i : L →ₐ[K] N) (f : M →ₐ[K] N) [Fintype (Fiber L M i)] :
    ∑ g : Fiber L M i, pair K f g.val = pair K (embRestr L f) i := by
  let := normedAlgebraOfIsometry i.toRingHom (emb_isometry i)
  have : IsScalarTower K L N := .of_algebraMap_eq fun x => (i.commutes x).symm
  have := LocalFld.finiteDimensional L M
  let e : (M →ₐ[L] N) ≃ Fiber L M i := fiberEquiv K L M N
  exact ((pair_restrict L f).trans (Fintype.sum_equiv e _ _ fun _ => rfl)).symm

variable (M) in
omit [LocalFld K] [IsUltrametricDist K] [IsUltrametricDist L] [NormSMulClass K L]
  [IsUltrametricDist M] [NormSMulClass K M] [IsUltrametricDist N] [NormSMulClass K N] in
lemma fiber_card (i : L →ₐ[K] N) :
    Nat.card (Fiber L M i) = Module.finrank L M := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K L N := .of_algebraMap_eq fun x => (i.commutes x).symm
  have := LocalFld.finiteDimensional L M
  exact (Nat.card_congr (fiberEquiv K L M N).symm).trans
    ((Nat.card_eq_fintype_card).trans (AlgHom.card ..))

end OAI.NumberTheory.Langlands.Ram
