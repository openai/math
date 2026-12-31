module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Projective

import OAI.NumberTheory.Langlands.AG.QC.Secs
import OAI.NumberTheory.Langlands.AG.QC.Vanish

import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.FTSepTools

import OAI.NumberTheory.Langlands.AG.Finite

/-! # Euler degree of projective space -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler
open AG Space

variable {k : Type} [Field k]

lemma deg_point [HigherAPI] : deg (pt k) 1 = 1 := by
  let M := QC.unit (pt k)
  let e : (M.H 0) ≃ₗ[k] k := (QC.secsEquiv M).trans (QC.ptSecEquiv M)
  calc
    _ = (M.chi : ℝ) := deg_e (QC.Line.one (pt k))
    _ = _ := by rw [(QC.Acyclic.of_affine .pt M).chi, e.finrank_eq]; simp

lemma deg_space [HigherAPI] [PBPushAPI] [Grass.API]
    {E : QC (pt k)} {d : ℕ} (he : E.HasRank (d+1)) :
    deg _ (c (ProjB.O1 E).cls ^ d) = 1 := by
  have hp : Proper (toPt (pt k)) := Proper.of_isIso (𝟙 (pt k))
  simpa [deg_point] using deg_hyper he hp 1 (Nat.lt_succ_self d)

end OAI.NumberTheory.Langlands.LatticeModifications.Euler
