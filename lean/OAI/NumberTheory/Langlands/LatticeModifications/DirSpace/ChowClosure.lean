module

public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace.Chow
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.AG.BundTensor

import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.VolumeDual.Dual

/-! # Volume identity in our shared rational Chow setting

Additional to the general statement by numerical degree definitions.
Here pass an arbitrary degree functional. `E` dual tangent.
-/

public section
open PowerSeries

namespace OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
open AG Vol
open scoped AG.Concrete

variable {k : Type} [Field k] [ChowField k] {X : Space k}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : ι → QC X} {n : ι → ℕ}

theorem simplex
    (h : ∀ i, (E i).HasRank (n i))
    (hn : ∀ i, 0 < n i)
    (d : ℕ) (deg : RA X →ₗ[ℝ] ℝ) (H : RA X)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    BProper (π E) ∧ BSmooth (π E) (∑ i, (n i - 1)) ∧
    -- Segre of tangent bundles.
    (∀ i, segreDual (E i) * totalChern (QC.dual ⟨E i,(h i).isBundle⟩) = 1) ∧
    -- Formula.
    (∀ j, 0 ≤ j →
      volume E n d deg H w j =
      expansion n d w (fun r a => deg (dp r H * ∏ i, coeff (a i) (s E i))) j) ∧
    -- Leading term.
    (∃ P : Polynomial ℝ, ∀ j, 0 ≤ j →
      volume E n d deg H w j =
        dp (∑ i, n i) j * (∏ i, (w i)⁻¹ ^ n i) * deg (dp d H) +
          j ^ ((∑ i, n i)+1) * P.eval j) := by
  refine ⟨bproper (fun i => (h i).isBundle),bsmooth h,
    fun i => VolumeDual.mul ⟨_,(h i).isBundle⟩ (h i),
    fun _ hj => volume_eq_expansion h hn d deg H hw hj, ?_⟩
  obtain ⟨P,hP⟩ := expansion_leading n d w
    (fun r a => deg (dp r H * ∏ i, coeff (a i) (s E i)))
  exact ⟨P,fun j hj => by
    rw [volume_eq_expansion h hn d deg H hw hj,hP]
    simp [s]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
