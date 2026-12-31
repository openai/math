module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.System
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Algebra

/-!
# Reading matrix geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}

open MatrixVolume

variable {ι κ : Type}

/-- Entrywise exact data of the actual-scale matrix of a graph. -/
structure Atlas (T : System t) (w : ι → ℝ) (P : ι → ι → LProfile G)
    (M : Sq T.M.n ι) : Prop where
  diagonal i : M i i = diagVal T.a (w i)
  off i j : i ≠ j → (P i j).coord T.mode = M j i

namespace Atlas
variable {w : ι → ℝ} {P : ι → ι → LProfile G} {M : Sq T.M.n ι} (h : Atlas T w P M)
include h

lemma width : width T.a M = w := by
  funext i
  rw [MatrixVolume.width, h.diagonal, width_diag T.M.n_pos T.M.a_pos.ne']

lemma sub (f : κ → ι) (inj : Function.Injective f) :
    Atlas T (fun i ↦ w (f i)) (fun i j ↦ P (f i) (f j)) (M.submatrix f f) where
  diagonal _ := h.diagonal _
  off _ _ n := h.off _ _ (inj.ne n)

lemma changeAt (i : ι) (s : ℝ) {w' : ι → ℝ} (same : ∀ j ≠ i, w' j = w j)
    (here : w' i = w i + s) :
    Atlas T w' P (bump T.a M i s) := by
  classical
  constructor
  · intro j
    rw [bump, Matrix.add_apply, h.diagonal]
    by_cases e : j = i
    · subst j
      rw [here]
      simp [diagVal, add_div, add_smul]
    · rw [same j e]
      simp [Matrix.single, Ne.symm e]
  · intro j k n
    rw [h.off j k n, bump, Matrix.add_apply]
    simp [Matrix.single, show ¬ (i = k ∧ i = j) by grind]

variable [Fintype ι] (sy : SymEdges Finset.univ P)
include sy

lemma herm : Herm T.M.A M := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    by_cases e : i = j
    · subst i; rw [h.diagonal]; simp [diagVal]
    · rw [← h.off _ _ e, ← h.off _ _ (Ne.symm e),
        ← sy.rev i (Finset.mem_univ _) j (Finset.mem_univ _)]
      simp
  · intro i j
    by_cases e : i = j
    · subst i
      rw [h.diagonal]
      exact T.M.A.smul_mem (one_mem _) _
    · rw [← h.off _ _ (Ne.symm e)]
      exact LProfile.coord_mem _ _

lemma read (pure : ∀ i j, T.pure (P i j)) :
    T.V.v M = t.vol Finset.univ w P := by
  rw [T.realizes (h.herm sy) sy pure h.off, h.width]

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
