module

public import OAI.NumberTheory.Transcendence.Geo.Betti.DiagonalClass
public import OAI.NumberTheory.Transcendence.Geo.Betti.TensorInverse
public import OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth

/-!
# Poincaré duality

Assembly node `Poincare`. For a compact pair of finite topological type
and field coefficients, the pairing is perfect, with explicit inverse
tensor given (up to sign) by the diagonal. Also in absolute form for a
compact complex manifold.
-/

@[expose] public section
noncomputable section

open Set Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cx.Pairing.Kunneth

variable {R : Type*} [CommRing R] {X : Cx} {Y : Cx} {Z : Cx}
  [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
  {p : Pairing X Y Z} (m : p.Kunneth R)
  {i j k : ℤ}

def component (m : p.Kunneth R) (h : i+j=k) :
    Z.H k →ₗ[R] X.H i ⊗[R] Y.H j :=
  GrTensor.π R h ∘ₗ (m.equiv k).symm.toLinearMap

lemma component_H (h : i+j=k) (x : X.H i) (y : Y.H j) :
    m.component h (p.H h x y) = x ⊗ₜ[R] y := by
  simp [component]

lemma component_H_ne (h : i+j=k) {s t : ℤ} (e : s+t=k) (ne : i ≠ s)
    (x : X.H s) (y : Y.H t) :
    m.component h (p.H e x y) = 0 := by
  simp [component, GrTensor.mk_eq, GrTensor.π_ι_ne _ h e ne]

lemma component_ext {a b : Z.H k}
    (h : ∀ i j (e : i+j=k), m.component e a = m.component e b) : a = b :=
  (m.equiv k).symm.injective (GrTensor.ext R h)

variable {X' : Cx} {Y' : Cx} {Z' : Cx}
  [X'.Scalar R] [Y'.Scalar R] [Z'.Scalar R]
  {p' : Pairing X' Y' Z'} (m' : p'.Kunneth R)

lemma component_naturality
    (a : ∀ i, X.H i →ₗ[R] X'.H i)
    (b : ∀ j, Y.H j →ₗ[R] Y'.H j)
    (c : Z.H k →ₗ[R] Z'.H k)
    (sq : ∀ {i j} (h : i+j=k) x y, c (p.H h x y) = p'.H h (a i x) (b j y))
    (h : i+j=k) (z : Z.H k) :
    m'.component h (c z) = TensorProduct.map (a i) (b j) (m.component h z) := by
  induction z using m.induction_on with
  | zero => simp
  | cup s t e x y =>
    rw [sq]
    by_cases ne : i = s
    · subst s; obtain rfl : j = t := by omega
      rw [component_H, component_H,TensorProduct.map_tmul]
    · rw [component_H_ne _ h e ne, component_H_ne _ h e ne, map_zero]
  | add _ _ hx hy => simp [hx,hy]

end OAI.NumberTheory.Transcendence.Cx.Pairing.Kunneth

open OAI.NumberTheory.Transcendence.Cx in
lemma TensorProduct.IsInverse.move_sign
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p : M →ₗ[R] N →ₗ[R] R} {t : M ⊗[R] N} {i : ℤ}
    (h : IsInverse p (sign i • t)) : IsInverse (sign i • p) t := by
  have e : (sign i : R) * (sign i : R) = 1 := by rw [← Int.cast_mul,sign_mul_self,Int.cast_one]
  have eq : (sign i : R) • p = sign i • p := LinearMap.ext fun x =>
    LinearMap.ext fun y => Int.cast_smul_eq_zsmul R (sign i) (p x y)
  rw [← eq]
  simpa only [Int.cast_smul_eq_zsmul, sign_smul_sign_smul] using h.smul _ _ e

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic Cx

lemma kun_compact (R : Type) [Field R] {X D U : Type}
    [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
    (b : C(D, X)) (fx : MVFinite X) (fd : MVFinite D) :
    (relExtCupRightMul U b R).Kunneth R :=
  kunneth_pair_right b fx fd fun _ => inferInstance

class Poincare : Prop extends TracePurity, Purity, SupportProducts where
  inverse (R : Type) [Field R] {X D U : Type}
    [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U] [Plots U]
    {b : C(D, X)} {j : C(U, X)} {d : ℕ} (p : CompactPair b j d)
    (fx : MVFinite X) (fd : MVFinite D)
    {i k : ℤ} (h : i+k=2*d) :
    TensorProduct.IsInverse (dualPair b j d h)
      (sign i • (kun_compact R b fx fd).component h (diagonalClass R b j d))

variable [Poincare] (R : Type) [Field R] {X D U : Type}
  [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U] [Plots U]
  {b : C(D, X)} {j : C(U, X)} {d : ℕ} {i k : ℤ}

omit [Poincare] in
lemma relCohom_subsingleton_neg {A : Type} [AddCommGroup A] (hi : i < 0) :
    Subsingleton (relCohom A b i) := by
  refine Cx.exact_iff.mpr fun x _ => ?_
  rw [show x = 0 from fiber.ext ((isGE i hi).allEq ..) ((isGE (i-1) (by omega)).allEq ..)]
  exact Cx.bdry_zero

namespace CompactPair

variable (p : CompactPair b j d) (fx : MVFinite X) (fd : MVFinite D)
include p fx fd

theorem isInverse (h : i+k=2*d) :
    TensorProduct.IsInverse (dualPair b j d h)
      (sign i • (kun_compact R b fx fd).component h (diagonalClass R b j d)) :=
  Poincare.inverse R p fx fd h

lemma finrank_dual (h : i+k=2*d) :
    Module.finrank R (cohom R U i) = Module.finrank R (relCohom R b k) :=
  (LinearEquiv.ofBijective _ (p.isInverse R fx fd h).bijective_left).finrank_eq.trans
    Subspace.dual_finrank_eq

lemma finite_open (i : ℤ) : Module.Finite R (cohom R U i) :=
  (p.isInverse R fx fd (add_sub_cancel i (2*d))).finite_left

lemma finite_rel (k : ℤ) : Module.Finite R (relCohom R b k) :=
  (p.isInverse R fx fd (sub_add_cancel (2*(d : ℤ)) k)).finite_right

lemma subsingleton_open (hi : 2*d < i) : Subsingleton (cohom R U i) := by
  have : Subsingleton (relCohom R b (2*d-i)) := relCohom_subsingleton_neg (by omega)
  exact (p.isInverse R fx fd (add_sub_cancel i (2*d))).bijective_left.1.subsingleton

lemma finrank_contractible [ContractibleSpace U] (k : ℤ) :
    Module.finrank R (relCohom R b k) = if k = 2*d then 1 else 0 := by
  split
  · subst k
    exact (LinearEquiv.ofBijective _ (p.traceMap_bijective R)).finrank_eq.trans (Module.finrank_self R)
  · have : Subsingleton (cohom R U (2*d-k)) := cohom_subsingleton_contractible (by omega)
    rw [← p.finrank_dual R fx fd (sub_add_cancel (2*(d : ℤ)) k)]
    exact Module.finrank_zero_of_subsingleton

end CompactPair

section Absolute

variable [CompactSpace U] (hU : BettiRegular U) (dim : PureDim U d) (fu : MVFinite U)
include hU dim fu

theorem isInverse_compact (h : i+k=2*d) :
    TensorProduct.IsInverse ((cupH h).compr₂ (compactTrace R U d))
      (sign i • (fu.kunneth R).component h (πH R _ _ (theta R d (diagonal U)))) := by
  have p := CompactPair.absolute hU dim
  let b := subVal (∅ : Set U)
  let j := ContinuousMap.id U
  have e : πH R _ _ (theta R d (diagonal U)) =
      πH R _ _ (diagonalClass R b j d) := by
    refine (p.pullH_πH_diagonalClass R).symm.trans ?_
    rw [show (ContinuousMap.id U).prodMap (.id U) = .id _ by rfl,pullH_id]
    rfl
  rw [e,(kun_compact R b fu .empty).component_naturality (fu.kunneth R)
    (fun _ => LinearMap.id) (πH R b) (πH R _ _) (fun h x y => πH_relExtCupRightH h x y),
    ← map_zsmul]
  refine (p.isInverse R fu .empty h).map _ _ surjective_id (πH_isEmpty R _ _).2 ?_
  intro x y
  simpa only [pullH_id,LinearMap.id_apply] using!
    (p.dualPair_pullH dim (fun _ => .id) h x y).symm

end Absolute
end OAI.NumberTheory.Transcendence.Betti
