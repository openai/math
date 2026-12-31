module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matrix
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesFrob
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # Interface: Frobenius and fixed-point matrices -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}


namespace Fix

variable {E' : Type} (σ : E ≃ E') {R : Type*} [Field R]

/-- Relabel variables via the factors. -/
def reindex : Frac n E R ≃+* Frac n E' R :=
  IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv R (σ.prodCongr (Equiv.refl (Fin n)))).toRingEquiv

lemma reindex_algebraMap (x : Coord n E R) :
    reindex σ (algebraMap _ (Frac n E R) x) = algebraMap (Coord n E' R) _
      (MvPolynomial.rename (σ.prodCongr (Equiv.refl (Fin n))) x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (MvPolynomial.renameEquiv R (σ.prodCongr (Equiv.refl (Fin n)))).toRingEquiv x

@[simp] lemma reindex_z (e : E) (i : Fin n) :
    reindex σ (z R e i) = z R (σ e) i := by simp [z, reindex_algebraMap]

@[simp] lemma reindex_scalar (r : R) :
    reindex σ (algebraMap R (Frac n E R) r) = algebraMap R _ r := by
  simp [coeff_eq, reindex_algebraMap]

end Fix

open Step Corr

variable (p k n E) [BM (Space k)] [Biv (Space k)]

class CorrMatrixFrob [CorrMatrix p k n E] : Prop where
  loc_baseF (d : ℤ) (σ : Equiv.Perm E) {u v : List (Step n E)}
    {α : Corr p k (u.map (Step.map σ)) (v.map (Step.map σ))}
    {i : ℤ} (ha : α.HasDegree i) (a : Idxs u) (b : Idxs v) :
    loc (baseF d σ α) b a = (p : Fix.Frac n E ℚ) ^ (d * i) *
      Fix.reindex σ.symm (loc α (Idxs.rename σ v b) (Idxs.rename σ u a))

end OAI.NumberTheory.Langlands.LatticeModifications
