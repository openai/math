module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Matrix
public import OAI.NumberTheory.Langlands.AbelShear

/-!
# Column block matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Matrix
open scoped Ac
open scoped Classical

variable {G : Ac} {X : G}
variable {R : Type} [Semiring R] (s : R →+* Mor X X) (c d : Col)

def west (R : Type) [Semiring R] (c d : Col) :
    Matrix (c.plus d).pos c.pos R :=
  of fun j i ↦ if Sum.inl i = j then 1 else 0

def east (R : Type) [Semiring R] (c d : Col) :
    Matrix (c.plus d).pos d.pos R :=
  of fun j i ↦ if Sum.inr i = j then 1 else 0

lemma lin_west :
    c.lin (c.plus d) s (west R c d) = bip.inl := by
  apply (c.pack _).ext_matrix ((c.plus d).pack _)
  intro i j
  rw [Col.lin, Pack.inc_lin_proj, west, of_apply, ← Mor.seq_assoc]
  change _ = ((c.plus d).pack X).inc (Sum.inl i) ≫ₐ _
  split
  · subst j
    rw [Pack.diag, map_one, Mor.one_def]
  · rename_i h
    rw [Pack.off _ h, map_zero]

lemma lin_east :
    d.lin (c.plus d) s (east R c d) = bip.inr := by
  apply (d.pack _).ext_matrix ((c.plus d).pack _)
  intro i j
  rw [Col.lin, Pack.inc_lin_proj, east, of_apply, ← Mor.seq_assoc]
  change _ = ((c.plus d).pack X).inc (Sum.inr i) ≫ₐ _
  split
  · subst j
    rw [Pack.diag, map_one, Mor.one_def]
  · rename_i h
    rw [Pack.off _ h, map_zero]

lemma lin_west_T :
    (c.plus d).lin c s (west R c d)ᵀ = bip.fst := by
  apply ((c.plus d).pack _).ext_matrix (c.pack _)
  intro i j
  rw [Col.lin, Pack.inc_lin_proj, transpose_apply, west, of_apply]
  change _ = _ ≫ₐ ((c.plus d).pack X).proj (Sum.inl j)
  split
  · subst i
    rw [Pack.diag, map_one, Mor.one_def]
  · rename_i h
    rw [Pack.off _ (Ne.symm h), map_zero]

def shearMat (M : Matrix d.pos c.pos R) :
    Matrix (c.plus d).pos (c.plus d).pos R :=
  1 + east R c d * (M * (west R c d)ᵀ)

lemma lin_mul (e : Col) (M : Matrix d.pos c.pos R) (N : Matrix e.pos d.pos R) :
    c.lin e s (N * M) = c.lin d s M ≫ₐ d.lin e s N :=
  (Pack.seq_lin ..).symm

lemma lin_shear (M : Matrix d.pos c.pos R) :
    (c.plus d).lin (c.plus d) s (shearMat c d M) = (bip.shear (c.lin d s M)).hom := by
  rw [shearMat, Col.lin, Pack.lin_add, Pack.lin_one]
  change _ + (c.plus d).lin (c.plus d) s _ = _
  rw [lin_mul, lin_mul, lin_east, lin_west_T]
  apply bip.ext_in <;> simp [Mor.add_seq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
