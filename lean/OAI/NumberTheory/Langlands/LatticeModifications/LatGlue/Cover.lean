module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Congr
public import Mathlib.RingTheory.Spectrum.Prime.Basic

import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Partitions on perfect Witt covers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.WittVector WittVector Matrix

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

variable {ι : Type} {s : ι → A}

def Cover (s : ι → A) : Prop := ∀ q : PrimeSpectrum A, ∃ i, s i ∉ q.asIdeal

lemma Cover.span (hs : Cover s) : Ideal.span (Set.range s) = ⊤ := by
  by_contra h
  obtain ⟨q,hq,h⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨i,hi⟩ := hs ⟨q, inferInstance⟩
  exact hi (h (Ideal.subset_span ⟨i,rfl⟩))

lemma Cover.partition [Fintype ι] [ZeroCast k p] (hs : Cover s) (d : ι → WittVector p A)
    (h : ∀ i, IsUnit (w (toAway (s i)) (d i))) :
    ∃ c : ι → WittVector p A, ∑ i, c i * d i = 1 := by
  have h' : Cover (fun i ↦ constantCoeff (d i)) := by
    intro q
    obtain ⟨i,hi⟩ := hs q
    let K := q.asIdeal.ResidueField
    let f := IsLocalization.Away.lift (S := AwayAlg (s i)) (s i)
      (g := algebraMap A K) (isUnit_iff_ne_zero.mpr
        (mt Ideal.algebraMap_residueField_eq_zero.mp hi))
    refine ⟨i, ?_⟩
    have e : IsUnit (algebraMap A (AwayAlg (s i)) (constantCoeff (d i))) :=
      (h i).map constantCoeff
    rw [← Ideal.algebraMap_residueField_eq_zero]
    simpa only [f, IsLocalization.Away.lift_eq] using (e.map f).ne_zero
  obtain ⟨b,hb⟩ : ∃ b : ι → A, ∑ i, b i • constantCoeff (d i) = 1 :=
    (Submodule.mem_span_range_iff_exists_fun _).mp
      ((Ideal.eq_top_iff_one _).mp h'.span)
  -- The unnormalized combination maps to 1, so is already a unit.
  have e : constantCoeff (∑ i, teichmuller p (b i) * d i) = 1 := by
    rw [map_sum]; simp only [map_mul]
    simpa using hb
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  refine (Ideal.eq_top_iff_one _).mp (Ideal.eq_top_of_isUnit_mem _
    (x := ∑ i, teichmuller p (b i) * d i) ?_ ?_)
  · exact Submodule.sum_mem _ (fun i _ ↦
      Ideal.mul_mem_left _ (teichmuller p (b i)) (Ideal.subset_span ⟨i,rfl⟩))
  · rw [isUnit_iff_coeff_zero]; change IsUnit (constantCoeff _)
    rw [e]
    exact isUnit_one

end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
