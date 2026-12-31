module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ProductMargin
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Prime
public import OAI.NumberTheory.Langlands.TensorProduct.AlgTensor
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Witness
import OAI.NumberTheory.Langlands.Schatten.Isometry

/-!
# Tensor submultiplicativity

Paper 3 §28. On the tensor representation split
`A ⊗ B - 1 = ((1-A*)⊗1) (A⊗B) + 1⊗(B-1)`
so that on the subrepresentation, each term can be estimated by contraction
for the compression of a single factor (`Margin.fee_le`). Done abstractly
given the two tensor-factor actions (`Margin`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

/-! ## Submultiplicativity of the prime weight -/

section

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open ContinuousLinearMap

variable {K : Type} [Group K] [TopologicalSpace K]

variable {ρ σ τ : UDual K}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {j : τ.Space →ₗᵢ[ℂ] E}

private lemma through (m : Margin ρ j) (n : Margin σ j)
    (A : Op ρ) (B : Op σ) (C : Op τ)
    (h : j.toContinuousLinearMap ∘L C =
      m.L A ∘L n.L B ∘L j.toContinuousLinearMap)
    (ha : A.adjoint ∘L A = 1) :
    m.comp (A.adjoint) ∘L C = n.comp B := by
  rw [Margin.comp_eq, comp_assoc, comp_assoc, h, ← comp_assoc (m.L _) (m.L _),
    ← m.mul, ha, m.id]
  rfl

private lemma shift (m : Margin ρ j) (n : Margin σ j)
    (A : Op ρ) (B : Op σ) (C : Op τ)
    (h : m.comp (A.adjoint) ∘L C = n.comp B) :
    C - 1 = (-m.comp (A - 1).adjoint) ∘L C + n.comp (B - 1) := by
  rw [map_sub, adjoint_one, map_sub, m.comp_one, neg_sub, sub_comp, h, map_sub, n.comp_one]
  change C - 1 = C - _ + _
  abel

private lemma split (m : Margin ρ j) (n : Margin σ j)
    (A : Op ρ) (B : Op σ) (C : Op τ)
    (h : j.toContinuousLinearMap ∘L C =
      m.L A ∘L n.L B ∘L j.toContinuousLinearMap)
    (ha : A.adjoint ∘L A = 1) (hc : ‖C‖ ≤ 1) :
    eTraceNorm (C - 1) / τ.dim ≤
      eTraceNorm (A - 1) / ρ.dim + eTraceNorm (B - 1) / σ.dim := by
  rw [shift m n A B C (through m n A B C h ha)]
  refine (ENNReal.div_le_div_right (eTraceNorm_add_le ..) _).trans ?_
  rw [ENNReal.add_div]
  refine add_le_add ?_ (n.fee_le _)
  refine (ENNReal.div_le_div_right (eTraceNorm_comp_le ..) _).trans ?_
  rw [eTraceNorm_neg]
  have ec : ‖C‖ₑ ≤ 1 := by rw [← ofReal_norm]; simpa using ENNReal.ofReal_le_ofReal hc
  refine (ENNReal.div_le_div_right (mul_le_of_le_one_right' ec) _).trans ?_
  simpa only [eTraceNorm_adjoint] using m.fee_le (A - 1).adjoint

lemma xi_one (ρ : UDual K) t : xi ρ t 1 = 1 :=
  congrArg LinearMap.toContinuousLinearMap (map_one (mode ρ t).act)

variable (m : Margin ρ j) (n : Margin σ j)
variable (h : ∀ k, j.toContinuousLinearMap ∘L compactOp τ k =
  m.L (compactOp ρ k) ∘L n.L (compactOp σ k) ∘L j.toContinuousLinearMap)

include h

lemma defect'_tensor (s t z) :
    defect' τ (s+t) z ≤ defect' ρ s z + defect' σ t z := by
  unfold defect' gap
  rw [xi_one, xi_one, xi_one]
  refine split m n _ _ _ ?_ ?_ (norm_xi_le ..)
  · have cis (a b) : Energy.cis (a+b) = Energy.cis a * Energy.cis b := by
      simp [Energy.cis, AddChar.map_add_eq_mul]
    rw [xi_eq, xi_eq, xi_eq, add_mul, cis, map_smul, map_smul, comp_smul, smul_comp,
      smul_comp, comp_smul, smul_smul, h]
  · rw [xi_star, ← xi_m, inv_mul_cancel, xi_one]

variable [MeasurableSpace K] [BorelSpace K] [Wave K]

lemma weight'_tensor (s t) :
    weight' τ (s+t) - 1 ≤ (weight' ρ s - 1) + (weight' σ t - 1) := by
  unfold weight'
  simp only [ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
  have c : Continuous (defect' ρ s) := by
    change Continuous ((Function.uncurry (defect' ρ)) ∘ fun z => (s,z))
    exact (continuous_defect' ρ).comp (continuous_const.prodMk continuous_id)
  rw [← lintegral_add_left c.measurable]
  exact lintegral_mono fun z => defect'_tensor m n h s t z

end

/-! ## Prime weight on irreducibles in a tensor product -/

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open scoped _root_.TensorProduct
open _root_.TensorProduct (mapL)
open ContinuousLinearMap

variable {K : Type} [Group K] [TopologicalSpace K]

abbrev Duo (ρ σ : UDual K) := ρ.Space ⊗[ℂ] σ.Space

variable {ρ σ τ : UDual K} {j : τ.Space →ₗᵢ[ℂ] Duo ρ σ}

/-- Realizes τ as an irreducible subrepresentation of ρ ⊗ σ. -/
def Branch (j : τ.Space →ₗᵢ[ℂ] Duo ρ σ) : Prop :=
  ∀ k, j.toContinuousLinearMap ∘L compactOp τ k =
    mapL (compactOp ρ k) (compactOp σ k) ∘L j.toContinuousLinearMap

private lemma adj_compact k : (compactOp ρ k⁻¹).adjoint = compactOp ρ k := by
  simpa [xi_eq, Energy.cis] using xi_star ρ 0 (1,k⁻¹)

namespace Branch

private lemma cov (h : Branch j) k (x y : Op ρ) (a b : Op σ)
    (hx : compactOp ρ k ∘L x = y ∘L compactOp ρ k)
    (ha : compactOp σ k ∘L a = b ∘L compactOp σ k) :
    let J := j.toContinuousLinearMap
    compactOp τ k ∘L J.adjoint ∘L mapL x a ∘L J =
      J.adjoint ∘L mapL y b ∘L J ∘L compactOp τ k := by
  have adj := congrArg ContinuousLinearMap.adjoint (h k⁻¹)
  rw [adjoint_comp, adjoint_comp, TensorProduct.adjoint_mapL,
    adj_compact, adj_compact, adj_compact] at adj
  dsimp
  rw [← comp_assoc, adj, comp_assoc, ← comp_assoc (mapL ..), ← TensorProduct.mapL_comp,
    hx, ha, TensorProduct.mapL_comp, comp_assoc (mapL ..), ← h k]

private def left (h : Branch j) : Margin ρ j where
  L := LinearMap.toContinuousLinearMap
    { toFun := fun A => mapL A 1
      map_add' := fun A B => TensorProduct.mapL_add_left A B _
      map_smul' := fun c A => TensorProduct.mapL_smul_left c A _ }
  id := TensorProduct.mapL_id_id
  mul A B := TensorProduct.mapL_comp A B (1 : Op σ) (1 : Op σ)
  star A := by
    change mapL A.adjoint (1 : Op σ) = (mapL A 1).adjoint
    rw [TensorProduct.adjoint_mapL, adjoint_one]
  cov k A B hx := cov h k A B 1 1 hx rfl

private def right (h : Branch j) : Margin σ j where
  L := LinearMap.toContinuousLinearMap
    { toFun := mapL 1
      map_add' := TensorProduct.mapL_add_right _
      map_smul' := fun c A => TensorProduct.mapL_smul_right c _ A }
  id := TensorProduct.mapL_id_id
  mul A B := TensorProduct.mapL_comp (1 : Op ρ) (1 : Op ρ) A B
  star A := by
    change mapL (1 : Op ρ) A.adjoint = (mapL 1 A).adjoint
    rw [TensorProduct.adjoint_mapL, adjoint_one]
  cov k A B hx := cov h k 1 1 A B rfl hx

variable [MeasurableSpace K] [BorelSpace K] [Wave K]

theorem weight'_tensor_le (h : Branch j) (s t) :
    weight' τ (s+t) - 1 ≤ (weight' ρ s - 1) + (weight' σ t - 1) := by
  refine weight'_tensor (left h) (right h) (fun k => ?_) s t
  rw [← comp_assoc, h k]
  congr 1
  exact TensorProduct.mapL_comp (compactOp ρ k) (1 : Op ρ) (1 : Op σ) (compactOp σ k)

theorem weight'_le (h : Branch j) (s t) :
    weight' τ (s+t) ≤ weight' ρ s * weight' σ t := by
  have aux (a b c : ℝ≥0∞) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c - 1 ≤ (a-1) + (b-1)) :
      c ≤ a * b := by
    calc
      c ≤ (a-1) + (b-1) + 1 := tsub_le_iff_right.mp hc
      _ = (a-1) + b := by rw [add_assoc, tsub_add_cancel_of_le hb]
      _ ≤ (a-1)*b + b := add_le_add (le_mul_of_one_le_right' hb) le_rfl
      _ = a * b := by conv_rhs => rw [← tsub_add_cancel_of_le ha, add_mul, one_mul]
  exact aux _ _ _ (one_le_weight' ..) (one_le_weight' ..) (h.weight'_tensor_le s t)

end Branch

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
