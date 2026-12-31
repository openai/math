module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Numbered shelves -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shelf

open Matrix

variable {ι κ : Type} {n : ℕ} {E B R : Type}
    (s : Shelf ι n E B) (e : ι ≃ κ)

def reindex : Shelf κ n E B :=
  ⟨s.col.trans e.toEmbedding⟩

def numbered [Fintype ι] : Shelf (Fin (Fintype.card ι)) n E B :=
  s.reindex (Fintype.equivFin ι)

variable [CommRing R] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

lemma reindex_fill_apply (x : B → Gauge n E R) (i j) :
    ((s.reindex e).fill x).val (e i) (e j) = (s.fill x).val i j := by
  have h : ∀ b u k, e (s.strip b u k) = (s.reindex e).strip b u k := fun _ _ _ => rfl
  induction i, j using s.entry_induction with
  | diag => rw [h, h, fill_diag, fill_diag]
  | other _ _ _ _ hj =>
    rw [fill_other _ _ hj, h, fill_other]
    exact fun ⟨k, hk⟩ => hj ⟨k, e.injective hk⟩
  | row _ _ hi =>
    rw [fill_row _ _ hi, fill_row]
    · simp
    exact fun ⟨k, hk⟩ => hi ⟨k, e.injective hk⟩

lemma reindex_fill_back (x : B → Gauge n E R) :
    Units.map (Matrix.reindexRingEquiv R e.symm).toRingHom.toMonoidHom
      ((s.reindex e).fill x) = s.fill x := by
  ext i j
  exact reindex_fill_apply ..

end OAI.NumberTheory.Langlands.LatticeModifications.Shelf
