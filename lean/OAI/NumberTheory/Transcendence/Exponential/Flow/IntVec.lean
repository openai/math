module

public import OAI.NumberTheory.Transcendence.Exponential.Flow.Core
public import OAI.NumberTheory.Transcendence.Shared.TensorWedge

/-!
# Integral vectors for matrix arguments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open Matrix TPower

variable {ι κ : Type} {v : ι → ℝ}

/-- Vector with integral entries. -/
def IsIntVec (v : ι → ℝ) : Prop :=
  ∀ i, ∃ n : ℤ, ↑n = v i

theorem IsIntVec.cast (v : ι → ℤ) : IsIntVec (fun i => (v i : ℝ)) :=
  fun _ => ⟨_, rfl⟩

theorem IsIntVec.lift (hv : IsIntVec v) :
    ∃ w : ι → ℤ, v = fun i => (w i : ℝ) := by
  choose w hw using hv
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem IsIntVec.add {w : ι → ℝ} (hv : IsIntVec v) (hw : IsIntVec w) :
    IsIntVec (v + w) :=
  fun i => (Int.castRingHom ℝ).range.add_mem (hv i) (hw i)

theorem IsIntVec.sub {w : ι → ℝ} (hv : IsIntVec v) (hw : IsIntVec w) :
    IsIntVec (v - w) :=
  fun i => (Int.castRingHom ℝ).range.sub_mem (hv i) (hw i)

theorem IsIntMat.mulVec [Fintype ι] {A : Matrix κ ι ℝ}
    (hA : IsIntMat A) (hv : IsIntVec v) :
    IsIntVec (A *ᵥ v) :=
  fun i => (Int.castRingHom ℝ).range.sum_mem fun j _ =>
    (Int.castRingHom ℝ).range.mul_mem (hA i j) (hv j)

theorem IsIntVec.one_le_norm [Fintype ι] (hv : IsIntVec v) (hne : v ≠ 0) :
    1 ≤ ‖v‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨n, hn⟩ := hv i
  have hn' : n ≠ 0 := by intro he; exact hi (by simp [← hn, he])
  refine le_trans ?_ (norm_le_pi_norm v i)
  rw [← hn, Real.norm_eq_abs]
  exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn'; omega)

theorem isClosed_setOf_isIntVec : IsClosed {v : ι → ℝ | IsIntVec v} := by
  unfold IsIntVec
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    (show Continuous (fun v : ι → ℝ => v i) from continuous_apply i)

variable {d : Type} [Fintype d]

theorem isIntVec_wedge [DecidableEq d] {v : d → ι → ℝ} (hv : ∀ i, IsIntVec (v i)) :
    IsIntVec (wedge v) := by
  choose w hw using (fun i => (hv i).lift)
  have he : v = fun i => (Int.castRingHom ℝ) ∘ w i := funext hw
  rw [he, wedge_map]
  exact .cast _

theorem IsIntMat.tmat {A : Matrix κ ι ℝ} (hA : IsIntMat A) :
    IsIntMat (tmat d A) :=
  fun _ _ => (Int.castRingHom ℝ).range.prod_mem fun _ _ => hA _ _

theorem IsRatMat.tLie [DecidableEq ι] [DecidableEq d]
    {A : Mat ι} (hA : IsRatMat A) :
    IsRatMat (tLie d A) := by
  choose B hB using hA
  let f := (Rat.castHom ℝ)
  have he : A = (of B).map f := (Matrix.ext hB).symm
  rw [he, tLie_map]
  exact fun _ _ => ⟨_, rfl⟩

end OAI.NumberTheory.Transcendence.Exponential.Flow
