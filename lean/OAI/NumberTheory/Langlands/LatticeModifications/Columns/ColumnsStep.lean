module

public import OAI.NumberTheory.Langlands.LatticeModifications.Columns.Columns
public import OAI.NumberTheory.Langlands.LatticeModifications.Adapted

/-!
# Diagonal modifications of column lattices
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Columns

open Function Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {L M : Submodule A (ι → R)}
  {B : Type} [CommRing B] {π : A →+* B} {z : A}

lemma diag_adapted (h : Injective (algebraMap A R)) (g : (Matrix ι ι R)ˣ)
    (p : ι → Prop) [DecidablePred p] (d : (Matrix ι ι R)ˣ)
    (hd : d.val = diagonal (fun i => if p i then algebraMap A R z else 1)) :
    Adapted z p (span A (g*d)) (coords (g := g) h rfl) := by
  let D := diagonal (fun i => if p i then z else 1)
  have e : g.val * (algebraMap A R).mapMatrix D = (g*d).val := by
    change _ = g.val * d.val
    rw [hd]
    congr 1
    ext i j
    change algebraMap A R (D i j) = _
    simp [D,diagonal_apply, apply_ite (algebraMap A R)]
  refine ⟨span_le_iff.mpr ⟨_,e⟩, fun x => ?_⟩
  let u := coords (g := g) h rfl
  have eq : build A g (u x) = x.val := build_coords ..
  constructor
  · rintro ⟨y,hy⟩ i hi
    rw [build_change e, ← eq] at hy
    change z ∣ u x i
    rw [← build_injective _ _ h hy, mulVec_diagonal, ite_eq_left hi]
    exact dvd_mul_right ..
  · intro hx
    have dvd (i) : (if p i then z else 1) ∣ u x i := by
      split
      · exact hx _ ‹_›
      · exact one_dvd _
    choose y hy using dvd
    have hy' : D *ᵥ y = u x := funext fun i => by rw [mulVec_diagonal]; exact (hy i).symm
    exact ⟨y, by rw [build_change e, hy', eq]⟩

lemma diag_modification (h : Injective (algebraMap A R)) (H : Leg z π)
    (g : (Matrix ι ι R)ˣ) (p : ι → Prop) [DecidablePred p] (d : (Matrix ι ι R)ˣ)
    (hd : d.val = diagonal (fun i => if p i then algebraMap A R z else 1)) :
    IsModification z π (Nat.card (Subtype p)) (span A g) (span A (g*d)) :=
  (diag_adapted h g p d hd).modification H

lemma modification_iff [IsLocalRing A] (h : Injective (algebraMap A R)) (H : Leg z π)
    (hL : IsBC (inc L)) (hR : HasRank A L (Nat.card ι))
    (p : ι → Prop) [DecidablePred p] (d : (Matrix ι ι R)ˣ)
    (hd : d.val = diagonal (fun i => if p i then algebraMap A R z else 1)) :
    IsModification z π (Nat.card (Subtype p)) L M ↔
      ∃ g, span A g = L ∧ span A (g*d) = M := by
  constructor
  · intro hm
    obtain ⟨e,he⟩ := hm.exists_adapted H hR p
    obtain ⟨g,rfl,hg⟩ := exists_build hL e
    have eq : coords (g := g) h rfl = e := by
      apply LinearEquiv.ext; intro x
      apply build_injective A g h
      rw [build_coords,hg]
    rw [← eq] at he
    exact ⟨_,rfl,(diag_adapted h g p d hd).unique he⟩
  · rintro ⟨g,rfl,rfl⟩
    exact diag_modification h H g p d hd

end OAI.NumberTheory.Langlands.LatticeModifications.Columns
