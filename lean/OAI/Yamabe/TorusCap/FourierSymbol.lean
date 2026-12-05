module
public import OAI.Yamabe.TorusCap.FourierBlockData
import OAI.Yamabe.TorusCap.BoundaryFieldLaws
import Mathlib.Tactic.LinearCombination

namespace OAI

/-!
# Boundary Hessian symbols

Weitzenböck square on a Hartley coefficient pair, and consequences:
block symmetry, kernel, physical constraint, ellipticity estimates.
-/

noncomputable section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 8

namespace BoundaryFiber.HodgeIdentities

/-! ## Elementary Weitzenböck computation -/

/-- Squaring the contraction of commuting derivatives against
Clifford matrices. -/
private theorem clifford_square {E ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C D : ι → E →L[ℝ] E) (A : E →L[ℝ] E)
    (hA : ∀ x, A x = ∑ i, C i (D i x))
    (cliff : ∀ i j x, C i (C j x) + C j (C i x) =
      if i = j then -(x + x) else 0)
    (comm : ∀ i j x, D i (D j x) = D j (D i x))
    (comm' : ∀ i j x, D i (C j x) = C j (D i x)) (x : E) :
    A (A x) = -∑ i, D i (D i x) := by
  have sq : A (A x) = ∑ i, ∑ j, C i (C j (D i (D j x))) := by
    simp only [hA, map_sum, comm']
  have sq' : A (A x) = ∑ i, ∑ j, C j (C i (D i (D j x))) := by
    rw [sq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun y => C j (C i y)) (comm j i x)
  apply smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
  simp only [two_smul ℝ]
  nth_rw 1 [sq]
  rw [sq']
  simp only [← Finset.sum_add_distrib, cliff]
  simp [Finset.sum_neg_distrib, Finset.sum_add_distrib]

/-! ## Order and ellipticity from the square identity -/

/-- General estimate for a family of first-order symbols
with the Euclidean square identity at parameter zero.
Perturbation zeroth-order, linear in parameters. -/
private theorem symbol_estimates
    {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (A : T → (Fin 3 → ℤ) → E →L[ℝ] E)
    (symm : ∀ k, (A 0 k).toLinearMap.IsSymmetric)
    (square : ∀ k x, A 0 k (A 0 k x) = (mu k ^ 2 - 1) • x)
    (shift : T →L[ℝ] E →L[ℝ] E)
    (add : ∀ t k, A t k = A 0 k + shift t)
    (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : T, ‖t‖ ≤ M → ∀ k x,
      ‖A t k x‖ ≤ C * (1 + ‖k‖) * ‖x‖ ∧
      (1 + ‖k‖) * ‖x‖ ≤ C * (‖A t k x‖ + ‖x‖) := by
  obtain ⟨U, hU, upper⟩ := mu_bound
  obtain ⟨L, hL, lower⟩ := bound_mu
  let P := ‖shift‖ * |M|
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨max (U + P) (L * (1 + P)), by positivity, ?_⟩
  intro t ht k x
  have mass := mu_pos k
  have sq : ‖A 0 k x‖ ^ 2 + ‖x‖ ^ 2 = (mu k * ‖x‖) ^ 2 := by
    have h : ⟪A 0 k x, A 0 k x⟫ = ⟪x, A 0 k (A 0 k x)⟫ := symm k x _
    rw [square, real_inner_smul_right] at h
    simp only [real_inner_self_eq_norm_sq] at h
    rw [h]
    ring
  have sh : ‖shift t x‖ ≤ P * ‖x‖ := calc
    _ ≤ ‖shift‖ * ‖t‖ * ‖x‖ := shift.le_opNorm₂ t x
    _ ≤ _ := by
      have := ht.trans (le_abs_self _)
      unfold P
      gcongr
  constructor
  · calc
      _ ≤ ‖A 0 k x‖ + ‖shift t x‖ := by rw [add t k]; exact norm_add_le _ _
      _ ≤ mu k * ‖x‖ + P * ‖x‖ := by
        refine add_le_add (le_of_sq_le_sq ?_ (by positivity)) sh
        rw [← sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ U * (1 + ‖k‖) * ‖x‖ + P * (1 + ‖k‖) * ‖x‖ := by
        have := le_mul_of_one_le_right hP (le_add_of_nonneg_right (norm_nonneg k))
        specialize upper k
        gcongr
      _ = (U + P) * (1 + ‖k‖) * ‖x‖ := by rw [add_mul U P, add_mul]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc
      _ ≤ L * mu k * ‖x‖ := mul_le_mul_of_nonneg_right (lower k) (norm_nonneg _)
      _ ≤ L * (‖A 0 k x‖ + ‖x‖) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hL.le
        apply le_of_sq_le_sq _ (by positivity)
        rw [← sq, add_sq]
        exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
      _ ≤ L * (‖A t k x‖ + P * ‖x‖ + ‖x‖) := by
        have h : A 0 k x = A t k x - shift t x := by rw [add t k]; simp
        rw [h]
        gcongr
        exact (norm_sub_le ..).trans (by gcongr)
      _ ≤ L * (1 + P) * (‖A t k x‖ + ‖x‖) := by
        have h : 0 ≤ L * P * ‖A t k x‖ := by positivity
        linear_combination h
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ## Fiber identities -/

private theorem inner_ad (a) (x y : BoundaryFiber) :
    ⟪ad a x, y⟫ = -⟪x, ad a y⟫ := by
  have hb : ⟪GaugeAlgebra.bracket a x.normal, y.normal⟫ = -⟪x.normal, GaugeAlgebra.bracket a y.normal⟫ := by
    simpa [TangentialFiber.adjoint_vec] using TangentialFiber.inner_adjoint a (TangentialFiber.vec 0 x.normal) (TangentialFiber.vec 0 y.normal)
  simp only [inner_def, normal_ad, tan_ad, hb, TangentialFiber.inner_adjoint]
  abel

private theorem inner_sym (i) (x y : BoundaryFiber) :
    ⟪sym i x, y⟫ = -⟪x, sym i y⟫ := by
  simp only [inner_def, normal_sym, tan_sym, inner_sub_left, inner_sub_right,
    TangentialFiber.inner_vec_left, TangentialFiber.inner_vec_right, TangentialFiber.inner_sym]
  abel

private theorem sym_ad (i) (a) (x : BoundaryFiber) :
    sym i (ad a x) = ad a (sym i x) :=
  ext (by simp) (by simp [TangentialFiber.adjoint_vec, TangentialFiber.sym_adjoint])

private theorem ad_center_comm (t i r j x) :
    ad ((flatReference t).connection i) (ad ((flatReference r).connection j) x) =
      ad ((flatReference r).connection j) (ad ((flatReference t).connection i) x) := by
  apply ext
  · simpa using congrArg (fun w : TangentialFiber => w.connection 0)
      (TangentialFiber.adjoint_center_comm t i r j (TangentialFiber.vec 0 x.normal))
  · simp only [tan_ad]; exact TangentialFiber.adjoint_center_comm ..

private theorem sym_anticomm (i j : Fin 3) (x : BoundaryFiber) :
    sym i (sym j x) + sym j (sym i x) = if i = j then -(x + x) else 0 := by
  apply ext
  · have h := TangentialFiber.a_sym_anticomm j i x.tan
    simp [Pi.single_apply, eq_comm (a := j) (b := i), apply_ite, eq_neg_of_add_eq_zero_left h]
    split <;> abel
  · simp only [tan_add, tan_sym, map_sub, normal_sym]
    have hr : (if i = j then -(x + x) else 0).tan =
        -(if i = j then x.tan + x.tan else 0) := by split <;> simp
    rw [hr]
    linear_combination (norm := abel)
      TangentialFiber.sym_anticomm i j x.tan - TangentialFiber.sym_vec_anticomm i j x.normal

/-! ## Clifford contraction on a frequency pair -/

private theorem inner_pair_sym (i x y) :
    ⟪CoefficientPair.map (sym i) x, y⟫ = -⟪x, CoefficientPair.map (sym i) y⟫ := by
  simp [inner_sym, add_comm]

private theorem inner_nablaBlock (t k i x y) :
    ⟪nablaBlock t k i x, y⟫ = -⟪x, nablaBlock t k i y⟫ := by
  simp [nablaBlock, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_ad]
  ring

private theorem nablaBlock_sym (t k i j x) :
    nablaBlock t k i (CoefficientPair.map (sym j) x) = CoefficientPair.map (sym j) (nablaBlock t k i x) := by
  apply CoefficientPair.ext <;> simp [nablaBlock, sym_ad]

private theorem nablaBlock_comm (t r k i j x) :
    nablaBlock t k i (nablaBlock r k j x) = nablaBlock r k j (nablaBlock t k i x) := by
  have h :
      CoefficientPair.map (ad ((flatReference t).connection i)) (CoefficientPair.map (ad ((flatReference r).connection j)) x) =
      CoefficientPair.map (ad ((flatReference r).connection j)) (CoefficientPair.map (ad ((flatReference t).connection i)) x) := by
    apply CoefficientPair.ext <;> simp only [CoefficientPair.fst_map, CoefficientPair.snd_map] <;> exact ad_center_comm ..
  simp only [nablaBlock, add_apply, smul_apply,
    map_add, map_smul, smul_add, CoefficientPair.map_J, h]
  rw [smul_comm]
  abel

private theorem hessianBlock_apply (t k x) :
    hessianBlock t k x = ∑ i, CoefficientPair.map (sym i) (nablaBlock t k i x) := by
  simp [hessianBlock]

private theorem inner_hessianBlock (t k x y) :
    ⟪hessianBlock t k x, y⟫ = ⟪x, hessianBlock t k y⟫ := by
  simp only [hessianBlock_apply, inner_sum, sum_inner, inner_pair_sym, inner_nablaBlock,
    neg_neg, nablaBlock_sym]

public theorem hessianBlock_symm (t k) : (hessianBlock t k).toLinearMap.IsSymmetric :=
  inner_hessianBlock t k

private theorem hessianBlock_square (t k x) :
    hessianBlock t k (hessianBlock t k x) = -∑ i, nablaBlock t k i (nablaBlock t k i x) := by
  refine clifford_square _ _ _ (hessianBlock_apply t k) ?_
    (nablaBlock_comm t t k) (nablaBlock_sym t k) x
  intro i j y
  by_cases h : i = j <;> apply CoefficientPair.ext <;> simp [sym_anticomm, h]

private theorem norm_sq_hessianBlock (t k x) :
    ‖hessianBlock t k x‖ ^ 2 = ∑ i, ‖nablaBlock t k i x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_hessianBlock, hessianBlock_square, inner_neg_right,
    inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_nablaBlock, real_inner_self_eq_norm_sq]

public theorem hessianBlock_zero_iff (t k x) :
    hessianBlock t k x = 0 ↔ ∀ i, nablaBlock t k i x = 0 := by
  have h : ‖hessianBlock t k x‖ ^ 2 = 0 ↔ ∀ i, nablaBlock t k i x = 0 := by
    simp [norm_sq_hessianBlock, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simpa using h

public theorem hessianBlock_lowMode (t k r) {x} (hx : hessianBlock r k x = 0) :
    hessianBlock r k (hessianBlock t k x) = 0 := by
  rw [hessianBlock_zero_iff] at hx ⊢
  intro i
  rw [hessianBlock_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [nablaBlock_sym, nablaBlock_comm, hx, map_zero, map_zero]

private theorem nablaBlock_origin (k i x) :
    nablaBlock 0 k i x = freq k (Hexagonal.e i) • CoefficientPair.J x := by simp [nablaBlock]

public theorem hessianBlock_origin (k x) :
    hessianBlock 0 k x = ∑ i, freq k (Hexagonal.e i) • CoefficientPair.map (sym i) (CoefficientPair.J x) := by
  simp [hessianBlock_apply, nablaBlock_origin]

public theorem hessianBlock_sq_origin (k x) :
    hessianBlock 0 k (hessianBlock 0 k x) = (mu k ^ 2 - 1) • x := by
  rw [mu_sq]
  simp [hessianBlock_square, nablaBlock_origin, smul_smul, pow_two, Finset.sum_neg_distrib,
    Finset.sum_smul]

private theorem nablaBlock_swap (t k i x) :
    nablaBlock t (-k) i (CoefficientPair.swap x) = CoefficientPair.swap (nablaBlock t k i x) := by
  simp [nablaBlock, CoefficientPair.map_swap, CoefficientPair.J_swap]

public theorem hessianBlock_swap (t k x) :
    hessianBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (hessianBlock t k x) := by
  simp only [hessianBlock_apply, nablaBlock_swap, CoefficientPair.map_swap, map_sum]

private theorem map_comp_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x) :
    CoefficientPair.map (A ∘L B) x = CoefficientPair.map A (CoefficientPair.map B x) := by
  apply CoefficientPair.ext <;> simp

public theorem hessianBlock_add (t r : TorusAngles) (k) :
    hessianBlock (t + r) k = hessianBlock t k + CoefficientPair.map (potential r) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [hessianBlock, nablaBlock, potential, map_add, map_sum,
    sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    TangentialFiber.connectionComponent_apply, TangentialFiber.a_add, Pi.add_apply,
    map_comp_pair, Finset.sum_add_distrib, add_assoc]

private theorem full_estimates (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : TorusAngles, ‖t‖ ≤ M → ∀ k x,
      ‖hessianBlock t k x‖ ≤ C * (1 + ‖k‖) * ‖x‖ ∧
      (1 + ‖k‖) * ‖x‖ ≤ C * (‖hessianBlock t k x‖ + ‖x‖) :=
  symbol_estimates hessianBlock (hessianBlock_symm 0) hessianBlock_sq_origin (CoefficientPair.map ∘L potential)
    (fun t k => by simpa only [zero_add, ContinuousLinearMap.comp_apply] using hessianBlock_add 0 t k) M

/-! ## Normal and tangential components -/

private theorem tan_nablaBlock (t k i x) :
    CoefficientPair.map tanL (nablaBlock t k i x) = TorusCap.nablaBlock t k i (CoefficientPair.map tanL x) := by
  apply CoefficientPair.ext <;> simp [nablaBlock, TorusCap.nablaBlock]

private theorem normal_nablaBlock (t k i x) :
    CoefficientPair.map normalL (nablaBlock t k i x) =
      (freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map (GaugeAlgebra.bracket ((flatReference t).connection i)) :
        CoefficientPair GaugeAlgebra →L[ℝ] CoefficientPair GaugeAlgebra) (CoefficientPair.map normalL x) := by
  apply CoefficientPair.ext <;> simp [nablaBlock]

private theorem pair_normal_sym (i x) :
    CoefficientPair.map normalL (CoefficientPair.map (sym i) x) =
      CoefficientPair.map (TangentialFiber.connectionComponent i) (CoefficientPair.map tanL x) := by
  apply CoefficientPair.ext <;> simp

private theorem pair_tan_sym (i x) :
    CoefficientPair.map tanL (CoefficientPair.map (sym i) x) =
      CoefficientPair.map (TangentialFiber.sym i) (CoefficientPair.map tanL x) -
      CoefficientPair.map (TangentialFiber.vec i) (CoefficientPair.map normalL x) := by
  apply CoefficientPair.ext <;> simp

public theorem normal_hessianBlock (t k x) :
    CoefficientPair.map normalL (hessianBlock t k x) = divBlock t k (CoefficientPair.map tanL x) := by
  simp only [hessianBlock_apply, map_sum, pair_normal_sym, tan_nablaBlock, divBlock,
    sum_apply, ContinuousLinearMap.comp_apply]

public theorem tan_hessianBlock (t k x) :
    CoefficientPair.map tanL (hessianBlock t k x) =
      TorusCap.hessianBlock t k (CoefficientPair.map tanL x) - gradBlock t k (CoefficientPair.map normalL x) := by
  simp only [hessianBlock_apply, map_sum, pair_tan_sym, tan_nablaBlock, normal_nablaBlock,
    TorusCap.hessianBlock, gradBlock, sum_apply, ContinuousLinearMap.comp_apply,
    Finset.sum_sub_distrib]

public theorem hessianBlock_ofTan (t k x) :
    hessianBlock t k (CoefficientPair.map ofTan x) =
      CoefficientPair.map ofNormal (divBlock t k x) + CoefficientPair.map ofTan (TorusCap.hessianBlock t k x) :=
  pair_ext (by simp [normal_hessianBlock]) (by simp [tan_hessianBlock])

public theorem hessianBlock_ofNormal (t k x) :
    hessianBlock t k (CoefficientPair.map ofNormal x) = -CoefficientPair.map ofTan (gradBlock t k x) :=
  pair_ext (by simp [normal_hessianBlock]) (by simp [tan_hessianBlock])

public theorem hessianBlock_ofTan_zero_iff (t k x) :
    hessianBlock t k (CoefficientPair.map ofTan x) = 0 ↔ ∀ i, TorusCap.nablaBlock t k i x = 0 := by
  rw [hessianBlock_zero_iff]
  constructor
  · intro h i; simpa [tan_nablaBlock] using congrArg (CoefficientPair.map tanL) (h i)
  · intro h i
    exact pair_ext (by simp [normal_nablaBlock]) (by simp [tan_nablaBlock, h])

public theorem ofTan_lowMode (t k) {x} (hx : hessianBlock t k x = 0) :
    hessianBlock t k (CoefficientPair.map ofTan (CoefficientPair.map tanL x)) = 0 := by
  rw [hessianBlock_ofTan_zero_iff]
  rw [hessianBlock_zero_iff] at hx
  intro i
  rw [← tan_nablaBlock, hx, map_zero]

end BoundaryFiber.HodgeIdentities

namespace FourierIdentities

open BoundaryFiber (normalL tanL ofNormal ofTan
  inner_pair_ofNormal_left inner_pair_ofNormal_right inner_pair_ofTan_left inner_pair_ofTan_right
  norm_pair_tan_le norm_pair_normal_le norm_pair_ofTan)
open BoundaryFiber.HodgeIdentities

/-! ## Physical operators as subblocks -/

public theorem hessianBlock_symm (t k) : (hessianBlock t k).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪hessianBlock t k x, y⟫ = ⟪x, hessianBlock t k y⟫
  have h := inner_hessianBlock t k (CoefficientPair.map ofTan x) (CoefficientPair.map ofTan y)
  rw [inner_pair_ofTan_right, inner_pair_ofTan_left] at h
  simpa [tan_hessianBlock] using h

public theorem inner_divBlock (t k x y) :
    ⟪divBlock t k x, y⟫ = -⟪x, gradBlock t k y⟫ := by
  have h := inner_hessianBlock t k (CoefficientPair.map ofTan x) (CoefficientPair.map ofNormal y)
  rw [inner_pair_ofNormal_right, inner_pair_ofTan_left, tan_hessianBlock, normal_hessianBlock] at h
  simpa only [BoundaryFiber.pair_tan_ofTan, BoundaryFiber.pair_tan_ofNormal,
    BoundaryFiber.pair_normal_ofNormal, map_zero, zero_sub, inner_neg_right] using h

public theorem div_hessianBlock (t k x) : divBlock t k (hessianBlock t k x) = 0 := by
  simpa [normal_hessianBlock, tan_hessianBlock, normal_nablaBlock, map_sum] using
    congrArg (CoefficientPair.map normalL) (hessianBlock_square t k (CoefficientPair.map ofTan x))

public theorem hessianBlock_grad (t k x) : hessianBlock t k (gradBlock t k x) = 0 := by
  simpa [normal_hessianBlock, tan_hessianBlock, tan_nablaBlock, map_sum] using
    congrArg (CoefficientPair.map tanL) (hessianBlock_square t k (CoefficientPair.map ofNormal x))

public theorem hessianBlock_swap (t k x) :
    hessianBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (hessianBlock t k x) := by
  simpa [tan_hessianBlock, CoefficientPair.map_swap] using congrArg (CoefficientPair.map tanL)
    (BoundaryFiber.HodgeIdentities.hessianBlock_swap t k (CoefficientPair.map ofTan x))

public theorem divBlock_swap (t k x) :
    divBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (divBlock t k x) := by
  simpa [normal_hessianBlock, CoefficientPair.map_swap] using congrArg (CoefficientPair.map normalL)
    (BoundaryFiber.HodgeIdentities.hessianBlock_swap t k (CoefficientPair.map ofTan x))

public theorem gradBlock_swap (t k x) :
    gradBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (gradBlock t k x) := by
  simpa [tan_hessianBlock, CoefficientPair.map_swap] using congrArg (CoefficientPair.map tanL)
    (BoundaryFiber.HodgeIdentities.hessianBlock_swap t k (CoefficientPair.map ofNormal x))

public theorem hessianBlock_add (t r : TorusAngles) (k) :
    hessianBlock (t + r) k = hessianBlock t k + CoefficientPair.map (tangentialPotential r) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [hessianBlock, nablaBlock, tangentialPotential, map_add, map_sum,
    sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    TangentialFiber.connectionComponent_apply, TangentialFiber.a_add, Pi.add_apply,
    map_comp_pair, Finset.sum_add_distrib, add_assoc]

public theorem block_bounds (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : TorusAngles, ‖t‖ ≤ M → ∀ k,
      ‖hessianBlock t k‖ ≤ C * (1 + ‖k‖) ∧
      ‖divBlock t k‖ ≤ C * (1 + ‖k‖) ∧
      ∀ x, (1 + ‖k‖) * ‖x‖ ≤ C * (‖hessianBlock t k x‖ + ‖divBlock t k x‖ + ‖x‖) := by
  obtain ⟨C, hC, h⟩ := full_estimates M
  refine ⟨C, hC, fun t ht k => ⟨?_, ?_, ?_⟩⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    simpa [tan_hessianBlock] using (norm_pair_tan_le _).trans (h t ht k (CoefficientPair.map ofTan x)).1
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    simpa [normal_hessianBlock] using (norm_pair_normal_le _).trans (h t ht k (CoefficientPair.map ofTan x)).1
  · intro x
    have hh := (h t ht k (CoefficientPair.map ofTan x)).2
    rw [norm_pair_ofTan, hessianBlock_ofTan] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hC.le)
    rw [add_comm ‖hessianBlock t k x‖]
    exact (norm_add_le ..).trans (by simp)

public theorem gradBlock_bound (t : TorusAngles) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖gradBlock t k‖ ≤ C * (1 + ‖k‖) := by
  obtain ⟨C, hC, h⟩ := full_estimates ‖t‖
  refine ⟨C, hC, fun k => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  simpa [hessianBlock_ofNormal] using (h t le_rfl k (CoefficientPair.map ofNormal x)).1

end FourierIdentities
end Yamabe.TorusCap

end

end OAI
