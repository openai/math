module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input
public import OAI.NumberTheory.Langlands.FRep.Continuous

/-! Frobenius choices and continuity for G:split. -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (V : ZpMatRep ℓ (AbsGal ℚ) ι)

lemma continuous_qpRep_iff : V.qpRep.IsContinuous ↔ Continuous V := by
  change (FRep.ofMatrix V.qp).IsContinuous ↔ _
  rw [FRep.isContinuous_iff_matrix (FRep.ofMatrixBasis _)]
  change Continuous ((FRep.ofMatrix V.qp).toMatrix (FRep.ofMatrixBasis _)) ↔ _
  rw [FRep.toMatrix_ofMatrixBasis]
  have iso : Isometry (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) := by intro x y; rfl
  exact ⟨fun h => continuous_matrix fun i j =>
    iso.isEmbedding.continuous_iff.mpr (h.matrix_elem i j),
    fun h => continuous_matrix fun i j => iso.continuous.comp (h.matrix_elem i j)⟩

/-- Independence from choice of local arithmetic Frobenius lift and conjugation. -/
lemma charpoly_aFrob (v : FinPlace ℚ) (h : V.qpRep.UnramifiedAt v)
    (φ : AbsGal v.Comp) (hφ : AbsGal.degree _ φ = Multiplicative.ofAdd 1) (g : AbsGal ℚ) :
    (V v.aFrob).charpoly = (V (g * v.loc.galMap φ * g⁻¹)).charpoly := by
  let σ := AbsGal.aFrob v.Comp
  have hu := h (σ⁻¹*φ) ((AbsGal.mem_inertia ..).mpr (by
    rw [map_mul,map_inv,hφ,AbsGal.degree_aFrob,inv_mul_cancel]))
  have he : (V.qpRep.loc v).ρ σ = (V.qpRep.loc v).ρ φ := by
    nth_rw 1 [← mul_one ((V.qpRep.loc v).ρ σ)]
    rw [← hu, ← map_mul, mul_inv_cancel_left]
  have ee : V.qp v.aFrob = V.qp (v.loc.galMap φ) := Matrix.toLin'.injective he
  have ea : V v.aFrob = V (v.loc.galMap φ) :=
    Matrix.ext fun i j => Subtype.ext (congrFun (congrFun ee i) j)
  rw [ea, map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
