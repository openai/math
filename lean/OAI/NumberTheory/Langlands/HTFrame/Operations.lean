module

public import OAI.NumberTheory.Langlands.HTFrame.FrameBasic
import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.NumberTheory.Langlands.FRep.Polynomial
import OAI.NumberTheory.Langlands.CompoundRoots
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Tensor operations on frames
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame

open ArithmeticGeometry.Langlands Langlands

open Filter Topology Module Langlands.FRep
open scoped _root_.Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}

section
variable {K : Type} [Field K]
  {X Y : FRep (QpBar p) (AbsGal K)}
  {c : ClosureHom ℚ_[p] K} {σ : Gp p}
  {w : ι → ℤ} {v : κ → ℤ}
  {A : Matrix ι ι (Cp p)} {B : Matrix κ κ (Cp p)}

lemma nz (g : AbsGal K) : algebraMap ℚ_[p] (Cp p) (cycloQ K p g) ≠ 0 := by
  simpa using cycloQ_ne_zero p g

section
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : Basis ι (QpBar p) X} {b : Basis κ (QpBar p) Y}

lemma unit (D E : Matrix ι ι (Cp p)) (h : D * E = 1) : IsUnit D :=
  ⟨⟨D, E, h, mul_eq_one_comm.mp h⟩, rfl⟩

lemma IsFrame.tensor (ha : IsFrame c σ (X.toMatrix a) w A)
    (hb : IsFrame c σ (Y.toMatrix b) v B) :
    IsFrame c σ ((X.tensor Y).toMatrix (a.tensorProduct b))
      (fun i => w i.1 + v i.2) (A ⊗ₖ B) := by
  constructor
  · obtain ⟨a, rfl⟩ := ha.1
    obtain ⟨b, rfl⟩ := hb.1
    apply unit _ ((a⁻¹).val ⊗ₖ (b⁻¹).val)
    rw [← Matrix.mul_kronecker_mul, a.mul_inv, b.mul_inv, Matrix.one_kronecker_one]
  filter_upwards [ha.2, hb.2] with g hg hg'
  have hm : ((X.tensor Y).toMatrix (a.tensorProduct b) g).map (coeff σ) =
      ((X.toMatrix a g).map (coeff σ)) ⊗ₖ ((Y.toMatrix b g).map (coeff σ)) := by
    rw [show (X.tensor Y).toMatrix (a.tensorProduct b) g =
      X.toMatrix a g ⊗ₖ Y.toMatrix b g from TensorProduct.toMatrix_map ..]
    ext
    exact map_mul (coeff σ) _ _
  have hs : c.galMap g • (A ⊗ₖ B) = (c.galMap g • A) ⊗ₖ (c.galMap g • B) := by
    ext
    exact smul_mul' ..
  rw [hm, hs, ← Matrix.mul_kronecker_mul, hg, hg', Matrix.mul_kronecker_mul,
    diagonal, diagonal, Matrix.diagonal_kronecker_diagonal, diagonal]
  simp_rw [zpow_add₀ (nz g)]

lemma diagonal_mul_neg (t : Cp p) (ht : t ≠ 0) (w : ι → ℤ) :
    diagonal w t * diagonal (fun i => -w i) t = 1 := by
  rw [diagonal, diagonal, Matrix.diagonal_mul_diagonal]
  simp only [← zpow_add₀ ht, add_neg_cancel, zpow_zero, Matrix.diagonal_one]

lemma inv_pair {M : Type} [Monoid M] {a b c d a' b' c' d' : M}
    (h : a * b = c * d)
    (ha : a' * a = 1) (hb : b' * b = 1) (hc : c * c' = 1) (hd : d * d' = 1) :
    b' * a' = d' * c' :=
  left_inv_eq_right_inv (a := a * b)
    (by rw [← mul_assoc, mul_assoc b' a', ha, mul_one, hb])
    (by rw [h, ← mul_assoc, mul_assoc c d, hd, mul_one, hc])

lemma IsFrame.dual (ha : IsFrame c σ (X.toMatrix a) w A) :
    ∃ D, IsFrame c σ (X.dual.toMatrix a.dualBasis) (fun i => -w i) D := by
  obtain ⟨M, rfl⟩ := ha.1
  refine ⟨(M⁻¹).valᵀ, unit _ M.valᵀ ?_, ?_⟩
  · rw [← Matrix.transpose_mul, M.mul_inv, Matrix.transpose_one]
  filter_upwards [ha.2] with g hg
  apply Matrix.transpose_injective
  have he : ((X.dual.toMatrix a.dualBasis g).map (coeff σ))ᵀ =
      (X.toMatrix a g⁻¹).map (coeff σ) := by
    rw [show X.dual.toMatrix a.dualBasis g = (X.toMatrix a g⁻¹)ᵀ from
      LinearMap.toMatrix_transpose ..]
    rfl
  rw [Matrix.transpose_mul, Matrix.transpose_mul, he, diagonal, Matrix.diagonal_transpose,
    Matrix.transpose_transpose]
  refine inv_pair hg ?_ ?_ M.mul_inv (diagonal_mul_neg _ (nz g) w)
  · rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.map_one] <;> simp
  · let f := (MulSemiringAction.toRingHom _ (Cp p) (c.galMap g)).mapMatrix (m := ι)
    change f (M⁻¹).val * f M.val = 1
    rw [← map_mul, M.inv_mul, map_one]

end

section
open Set Set.powersetCard
variable [Fintype ι] [LinearOrder ι]
  {a : Basis ι (QpBar p) X}

omit [Fintype ι] in
lemma compound_diagonal (n : ℕ) (w : ι → ℤ) (z : Cp p) (hz : z ≠ 0) :
    (diagonal w z).compound n = diagonal (fun s => ∑ i ∈ s.val, w i) z := by
  unfold diagonal
  ext s t
  by_cases h : s = t
  · subst t
    rw [Matrix.diagonal_apply_eq, Matrix.compound_diag_of_upperTriangular]
    · simp only [Matrix.diagonal_apply_eq]
      generalize s.val = u
      induction u using Finset.induction_on with
      | empty => simp
      | insert _ _ h ih => rw [Finset.prod_insert h, Finset.sum_insert h, zpow_add₀ hz, ih]
    · exact fun i j h => Matrix.diagonal_apply_ne _ (Ne.symm h.ne)
  rw [Matrix.diagonal_apply_ne _ h, Matrix.compound_apply]
  obtain ⟨i, hi, hi'⟩ := (exists_mem_notMem_iff_ne s t).mp h
  obtain ⟨j, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro k
  rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne]
  exact fun he => hi' <| (mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨k, he.symm⟩

lemma IsFrame.exterior (ha : IsFrame c σ (X.toMatrix a) w A) (n : ℕ) :
    IsFrame c σ ((X.exterior n).toMatrix (a.exteriorPower n))
      (fun s => ∑ i ∈ s.val, w i) (A.compound n) := by
  constructor
  · obtain ⟨M, rfl⟩ := ha.1
    apply unit _ ((M⁻¹).val.compound n)
    rw [← Matrix.compound_mul, M.mul_inv, Matrix.compound_one]
  filter_upwards [ha.2] with g hg
  rw [show (X.exterior n).toMatrix (a.exteriorPower n) g =
    (X.toMatrix a g).compound n from LinearMap.toMatrix_exteriorPower_map ..]
  have hs : c.galMap g • A.compound n = (c.galMap g • A).compound n :=
    (Matrix.compound_map _ _ (MulSemiringAction.toRingHom _ (Cp p) (c.galMap g))).symm
  rw [hs, ← Matrix.compound_map, ← Matrix.compound_mul, hg, Matrix.compound_mul,
    compound_diagonal _ _ _ (nz g)]

end
end

variable [PeriodRings] [GeoFrameAPI]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [GeoLocalClosure K p]
  {X Y : FRep (QpBar p) (AbsGal K)}

public lemma tensor (h : X.LocalGeometric) (i : Y.LocalGeometric) (τ : PEmbedding p K) :
    (X.tensor Y).localHT τ = (X.localHT τ).bind fun x => (Y.localHT τ).map (x + ·) := by
  refine withChoice τ fun c hc σ he => ?_
  obtain ⟨⟨w, A, ha⟩, hw⟩ := h.htFrame c hc τ σ he (finBasis _ X)
  obtain ⟨⟨v, B, hb⟩, hv⟩ := i.htFrame c hc τ σ he (finBasis _ Y)
  rw [((h.tensor i).htFrame c hc τ σ he _).2 _ _ (ha.tensor hb)]
  simp_rw [hw w A ha, hv v B hb]
  rw [← Finset.univ_product_univ, Multiset.bind_map]
  rw [Finset.product_val]
  simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]

public lemma dual (h : X.LocalGeometric) (τ : PEmbedding p K) :
    X.dual.localHT τ = (X.localHT τ).map (-·) := by
  refine withChoice τ fun c hc σ he => ?_
  obtain ⟨⟨w, A, ha⟩, hw⟩ := h.htFrame c hc τ σ he (finBasis _ X)
  obtain ⟨_, hb⟩ := ha.dual
  rw [(h.dual.htFrame c hc τ σ he _).2 _ _ hb, hw w A ha, Multiset.map_map]
  rfl

public lemma exterior (h : X.LocalGeometric) (n : ℕ) (τ : PEmbedding p K) :
    (X.exterior n).localHT τ = ((X.localHT τ).powersetCard n).map Multiset.sum := by
  refine withChoice τ fun c hc σ he => ?_
  obtain ⟨⟨w, A, ha⟩, hw⟩ := h.htFrame c hc τ σ he (finBasis _ X)
  have hg := h.tensorGenerated (.exterior .self n)
  rw [(hg.htFrame c hc τ σ he _).2 _ _ (ha.exterior n), hw w A ha,
    Extensions.Multiset.powersetCard_univ_map, Multiset.map_map]
  rfl

end OAI.NumberTheory.Langlands.HTFrame
