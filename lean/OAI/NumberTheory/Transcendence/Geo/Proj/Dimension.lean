module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-!
# Irreducibility and dimension of relative projective space

Glue the irreducible affine charts. The charts overlap because of
the section [1 : ... : 1]. Compute dimension over a field from rdim.
-/

public section

open OAI.NumberTheory.Transcendence CategoryTheory Limits

namespace AlgebraicGeometry.PSpace

variable {ι : Type} (S : Scheme.{0})

private theorem overlap (i : ι) (s : S) :
    ∃ x, ∀ j : ι, x ∈ relChart S j := by
  have h : (1 : S.Line).Generates (fun _ : ι => (1 : S.Raw)) :=
    ⟨fun _ => LineBundle.reg_one _, fun _ => ⟨i, isUnit_one⟩⟩
  refine ⟨prod.lift (𝟙 S) h.hom s, fun j => ?_⟩
  change (prod.lift (𝟙 S) h.hom ≫ prod.snd) s ∈ chart j
  rw [prod.lift_snd, h.hasCoords.mem_chart]
  exact isUnit_one

theorem isIrreducible_relChart [IrreducibleSpace S] (i : ι) :
    IsIrreducible (relChart S i : Set ↥(S ⨯ PSpace ι)) := by
  rw [← opensRange_ofAffine]
  change IsIrreducible (Set.range (ofAffine S i))
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (ofAffine S i).continuous.continuousOn

theorem dense_relChart [IrreducibleSpace S] (i : ι) :
    Dense (relChart S i : Set ↥(S ⨯ PSpace ι)) := by
  obtain ⟨x, hx⟩ := overlap S i (Classical.ofNonempty)
  intro y
  obtain ⟨j, hj⟩ := exists_mem_relChart S y
  exact closure_mono Set.inter_subset_right
    (subset_closure_inter_of_isPreirreducible_of_isOpen (isIrreducible_relChart S j).2
      (relChart S i).isOpen ⟨x, hx j, hx i⟩ hj)

instance [IrreducibleSpace S] [Nonempty ι] : IrreducibleSpace ↥(S ⨯ PSpace ι) := by
  let i : ι := Classical.ofNonempty
  rw [irreducibleSpace_def, Set.top_eq_univ, ← (dense_relChart S i).closure_eq]
  exact (isIrreducible_relChart S i).closure

instance [Nonempty ι] : GeometricallyIrreducible (prod.fst : S ⨯ PSpace ι ⟶ S) := by
  constructor
  intro K _ y Z fst snd sq
  have h := sq.paste_horiz (IsPullback.of_hasBinaryProduct' ..).flip
  rw [terminal.comp_from] at h
  let e := h.flip.isoIsPullback _ _ (IsPullback.of_hasBinaryProduct' ..)
  exact (Scheme.homeoOfIso e).irreducibleSpace_iff.mpr inferInstance

theorem dim (K : Type) [Field K] (ι : Type) [Finite ι] [Nonempty ι] :
    topologicalKrullDim ↥(Sp K ⨯ PSpace ι) = ((Nat.card ι - 1 : ℕ) : WithBot ℕ∞) := by
  let x : ↥(Sp K ⨯ PSpace ι) := Classical.ofNonempty
  rw [← Scheme.Hom.rdim_eq_dim prod.fst x, rdim_fst]

end AlgebraicGeometry.PSpace
