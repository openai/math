module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MixPrinciple

/-!
# Indexing mixing matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

open scoped Kronecker

variable {R : Type} [RCLike R] {ι κ ν : Type}

lemma idx_move (e : ι ≃ κ) (g : Matrix ν ν R) :
    Matrix.reindex ((Equiv.refl ν).prodCongr e) ((Equiv.refl ν).prodCongr e)
      (mixMatrix ι g) = mixMatrix κ g := by
  classical
  rw [mixMatrix_eq, mixMatrix_eq, ← Matrix.kroneckerMap_reindex_right]
  simp

-- As PeriodRelations fixed_sum_iff.
lemma idx_split (ι κ : Type) (g : Matrix ν ν R) :
    Matrix.reindex (Equiv.prodSumDistrib ..) (Equiv.prodSumDistrib ..)
      (mixMatrix (ι ⊕ κ) g) =
      Matrix.fromBlocks (mixMatrix ι g) 0 0 (mixMatrix κ g) := by
  classical
  ext i j
  cases i <;> cases j <;> simp [mixMatrix_eq, Matrix.one_apply]

variable [DecidableEq ι]

lemma idx_unit (z : R) :
    Matrix.reindex (Equiv.punitProd ι) (Equiv.punitProd ι)
      (mixMatrix ι (z • (1 : Matrix Unit Unit R))) = z • 1 := by
  ext i j
  simp [mixMatrix_eq]

def slot (ι : Type) : Fin 2 × ι ≃ ι ⊕ ι :=
  (finTwoEquiv.prodCongr (.refl ι)).trans (Equiv.boolProdEquivSum _)

lemma idx_two (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix.reindex (slot ι) (slot ι) (mixMatrix ι g) =
      Matrix.fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1) := by
  rw [mixMatrix_eq]
  ext (_|_) (_|_) <;> rfl

variable [Fintype ι]

lemma scalar_unit {z : R} (h : ‖z‖ = 1) :
    star (z • (1 : Matrix ι ι R)) * (z • 1) = 1 := by
  have e : star z * z = 1 := (RCLike.conj_mul z).trans (by simp [h])
  rw [star_smul, star_one, smul_mul_assoc, Matrix.one_mul, smul_smul, e, one_smul]

lemma polar {z : R} (hz : z ≠ 0) :
    let p := (Real.exp (Real.log ‖z‖) : R) • (1 : Matrix ι ι R)
    p.det ≠ 0 ∧ ∃ c : R, ‖c‖ = 1 ∧ z • 1 = p * (c • 1) := by
  dsimp
  rw [Real.exp_log (norm_pos_iff.mpr hz)]
  obtain ⟨c,h,e⟩ := RCLike.exists_norm_mul_eq_self z
  refine ⟨?_, c, h, ?_⟩
  · simp [hz]
  · rw [smul_mul_assoc, Matrix.one_mul, smul_smul, mul_comm, e]

variable [Fintype κ] [DecidableEq κ]

lemma det_many {g : Matrix ι ι R} (h : g.det ≠ 0) :
    ((1 : Matrix κ κ R) ⊗ₖ g).det ≠ 0 := by simp [Matrix.det_kronecker, h]

-- As in PeriodRelations Maxwell.gl
lemma mix_commute (g : Matrix ι ι R) (u : Matrix κ κ R) :
    mixMatrix ι u * (1 ⊗ₖ g) = (1 ⊗ₖ g) * mixMatrix ι u := by
  rw [mixMatrix_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

end Rotor

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
