module

public import OAI.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-!
# Ideals and residue fields under a dense extension of valued fields

Let a valued field be dense in a second valued field, with the valuations
agreeing on the first field. Every element of the second valuation ring has
the same value and residue as some element of the first. Its value determines
which ideals contain it. Consequently every ideal of the second valuation ring
is extended from the first, and the canonical map of residue fields is an
isomorphism. The value group can be any linearly ordered commutative group.

The application to a local ring and its completion generalizes the
valuation and residue calculation in the abelian BSD formalization.
-/

public section

open Function IsLocalRing Topology

namespace OAI.RingTheory.Valuation

variable {Γ R S K L : Type*} [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [CommRing S] [Field K] [Field L] [Algebra R K] [Algebra S L]

variable {v : Valuation K Γ}
  [Valued L Γ] (hv : v.Integers R) (hw : (Valued.v (R := L)).Integers S)
  (f : K →+* L) (hf : ∀ a : K, Valued.v (f a) = v a) (hd : DenseRange f)
  (i : R →+* S) (hi : ∀ x : R, algebraMap S L (i x) = f (algebraMap R K x))

include hv hw hf hd hi

/-- Approximate a nonzero integral element to within its own valuation.
At zero one can take zero itself, preserving both the value and the residue. -/
theorem exists_value_eq_and_sub_lt_one (y : S) :
    ∃ x : R, Valued.v (algebraMap S L (i x)) = Valued.v (algebraMap S L y) ∧
      Valued.v (algebraMap S L (i x - y)) < 1 := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hn := (hw.valuation_pos_iff_ne_zero.mpr hy).ne'
  have hU :
      {z : L | Valued.v (z - algebraMap S L y) < Valued.v (algebraMap S L y)} ∈
        𝓝 (algebraMap S L y) := by
    rw [Valued.mem_nhds]
    exact ⟨Units.mk0 (Valued.v.restrict (algebraMap S L y)) (by simpa using hn),
      fun _ hz => Valued.v.restrict_lt_iff.mp hz⟩
  obtain ⟨a, ha⟩ := hd.mem_nhds hU
  have he := Valued.v.map_eq_of_sub_lt ha
  obtain ⟨x, rfl⟩ := hv.exists_of_le_one
    (((hf a).symm.trans he).trans_le (hw.map_le_one y))
  exact ⟨x, (congrArg Valued.v (hi x)).trans he, by
    rw [map_sub, hi]
    exact lt_of_lt_of_le ha (hw.map_le_one y)⟩

theorem map_comap_of_denseRange (J : Ideal S) : (J.comap i).map i = J :=
  map_comap_of_forall_exists_value_eq hw i
    (fun y => (exists_value_eq_and_sub_lt_one hv hw f hf hd i hi y).imp fun _ h => h.1) J

theorem bijective_residueField_map_of_denseRange [IsLocalRing R] [IsLocalRing S] [IsLocalHom i] :
    Bijective (ResidueField.map i) := by
  refine ⟨(ResidueField.map i).injective, fun b => ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective b
  obtain ⟨x, _, hx⟩ := exists_value_eq_and_sub_lt_one hv hw f hf hd i hi y
  refine ⟨residue R x, ?_⟩
  rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact (mem_maximalIdeal_iff hw).mpr hx

end OAI.RingTheory.Valuation

end
