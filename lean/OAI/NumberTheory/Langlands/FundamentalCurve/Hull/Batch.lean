module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Matrix
public import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Batching samples in a larger column
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle
open scoped Ac

variable {G : Ac}

abbrev CopiesOn (X : G) (J : Type) [Finite J] : G :=
  (Col.num J).eval X

variable (X : G) (I J : Type) [Fintype I] [Fintype J]

/-- The standard stack indexed by a product. -/
def stackPack :
    Pack X (bipro (fun _ : I ↦ CopiesOn X J)) (I × J) :=
  ((Col.copies J X).join (Pack.biproPack _ I)).re (Equiv.prodComm _ _)

/-- Reindex `I` rows to one column. -/
def stackIso :
    IsoA (bipro (fun _ : I ↦ CopiesOn X J)) (CopiesOn X (I × J)) :=
  (stackPack X I J).iso (Col.copies _ _) (IsoA.refl _)

/-- Put into row `i`. -/
def rowIn (i : I) : Mor (CopiesOn X J) (CopiesOn X (I × J)) :=
  bipro.incl (fun _ ↦ CopiesOn X J) i ≫ₐ (stackIso X I J).hom

/-- Take row `i`. -/
def rowOut (i : I) : Mor (CopiesOn X (I × J)) (CopiesOn X J) :=
  (stackIso X I J).inv ≫ₐ bipro.proj _ i

lemma inc_rowIn (i : I) (j : J) :
    (Col.copies J X).inc j ≫ₐ rowIn X I J i =
    (Col.copies (I × J) X).inc (i, j) := by
  rw [rowIn, ← Mor.seq_assoc]
  exact ((stackPack X I J).inc_map (Col.copies _ X) (aid X) (i, j)).trans (Mor.aid_seq _)

lemma rowOut_proj (i : I) (j : J) :
    rowOut X I J i ≫ₐ (Col.copies J X).proj j =
    (Col.copies (I × J) X).proj (i, j) := by
  rw [rowOut, Mor.seq_assoc]
  exact ((Col.copies (I × J) X).map_proj (stackPack X I J) (aid X) (i, j)).trans
    (Mor.seq_aid _)

lemma rowIn_lin {R : Type} [Semiring R] (s : R →+* Mor X X) (i : I)
    [DecidableEq I] [DecidableEq J] :
    rowIn X I J i =
    (Col.copies J X).lin (Col.copies _ X) s
      (Matrix.of fun a j ↦ if (i, j) = a then 1 else 0) := by
  apply (Col.copies J X).ext_matrix (Col.copies _ X)
  intro j a
  rw [Pack.inc_lin_proj, Matrix.of_apply, ← Mor.seq_assoc, inc_rowIn]
  split
  · subst a
    rw [Pack.diag, map_one, Mor.one_def]
  · rename_i h
    rw [Pack.off _ h, map_zero]

variable {X I J} [Abel G]

/-- Direct sum of cuts in rows of a larger column. -/
def batch (u : I → Sb (CopiesOn X J)) : Sb (CopiesOn X (I × J)) :=
  (stackIso X I J).hom.push (Sb.prodPi u)

lemma batch_le {u : I → Sb (CopiesOn X J)} {v} :
    batch u ≤ v ↔ ∀ i, (rowIn X I J i).push (u i) ≤ v := by
  simp only [batch, Mor.push_le_iff, Sb.prodPi_le_iff, rowIn, Mor.seq_pull]

lemma batch_eq_sup (u : I → Sb (CopiesOn X J)) :
    batch u = Finset.univ.sup fun i ↦ (rowIn X I J i).push (u i) := by
  apply eq_of_forall_ge_iff
  intro v
  simp only [batch_le, Finset.sup_le_iff, Finset.mem_univ, forall_const]

lemma mem_batch {u : I → Sb (CopiesOn X J)} {x} :
    x ∈ batch u ↔ ∀ i, rowOut X I J i x ∈ u i := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simpa [rowOut] using Sb.mem_prodPi.mp hy i
  · intro h
    refine ⟨(stackIso X I J).inv x, Sb.mem_prodPi.mpr fun i ↦ ?_, by simp⟩
    simpa [rowOut] using h i

lemma length_batch (u : I → Sb (CopiesOn X J)) (ℓ : Length G ℝ) :
    ℓ.sb (batch u) = ∑ i, ℓ.sb (u i) := by
  rw [batch, ℓ.sb_push_monic (stackIso X I J).hom_monic, ℓ.sb_prodPi]

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
