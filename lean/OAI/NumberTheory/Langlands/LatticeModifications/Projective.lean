module

public import OAI.NumberTheory.Langlands.LatticeModifications.Down
public import OAI.NumberTheory.Langlands.LatticeModifications.Lattice

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Projectivity across a modification

For a global argument not requiring premade charts, lift the projection
onto a direct summand modulo the leg (`e`; need not lift idempotently!).
The new lattice is then a retract of two copies of the old one:
`m ↦ (m,e(m)/z)`, `(x,y) ↦ x - e(x) + zy`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

namespace IsModification

private lemma lift_projector (h : IsModification z π r L M) (H : Leg z π)
    [Module.Projective R L] :
    ∃ e : L →ₗ[R] L, (∀ x, (↑(x - e x) : V) ∈ M) ∧
      ∀ x : L, (x : V) ∈ M → ∃ y, z • y = e x := by
  let q := (stepKernel π L M).mkQ
  have := h.hasRank.projective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id (Submodule.mkQ_surjective _)
  let f := s.comp (stepQuot π L M)
  obtain ⟨e, he⟩ : ∃ e : L →ₗ[R] L, ∀ x, toChange π L (e x) = f x := by
    let := π.toAlgebra
    let := Module.restrictScalars R B (Change π L)
    have := IsScalarTower.restrictScalars R B (Change π L)
    obtain ⟨e, he⟩ := Module.projective_lifting_property
      (ofSL (toChange (algebraMap R B) L)) (ofSL (S := B) f) H.surj_change
    exact ⟨e, DFunLike.congr_fun he⟩
  refine ⟨e, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← stepQuot_eq_zero H h.smul_mem, map_sub, sub_eq_zero]
    change _ = q (toChange π L (e x))
    rw [he]
    exact (DFunLike.congr_fun hs (stepQuot π L M x)).symm
  · rw [← H.change_eq_zero, he]
    simp [f, (stepQuot_eq_zero H h.smul_mem x).mpr hx]

lemma finiteProjective (h : IsModification z π r L M) (H : Leg z π)
    (hl : FiniteProjective R L) : FiniteProjective R M := by
  have := hl.projective
  obtain ⟨e, he, he'⟩ := h.lift_projector H
  let i := Submodule.inclusion h.le
  have hz : IsSMulRegular L z := H.regular.isSMulRegular
  choose f hf using fun x : M ↦ he' (i x) x.2
  let g : M →ₗ[R] L :=
    { toFun := f
      map_add' := fun x y ↦ hz (by simp [smul_add, hf])
      map_smul' := fun a x ↦ hz (by simp [smul_comm z a, hf]) }
  let u := L.subtype.comp ((LinearMap.id - e).coprod (LinearMap.lsmul R L z))
  let p : L × L →ₗ[R] M :=
    u.codRestrict M (fun x ↦ add_mem (he x.1) (h.smul_mem x.2.2))
  apply (hl.prod hl).retract (i.prod g) p
  refine LinearMap.ext fun m ↦ Subtype.ext ?_
  change ((i m - e (i m) + z • f m : L) : V) = m
  rw [hf, sub_add_cancel]
  rfl

lemma isLattice (h : IsModification z π r L M) (H : Leg z π)
    (hl : IsLattice z n L) : IsLattice z n M :=
  hl.replace H.regular (h.finiteProjective H hl.hasRank.toFiniteProjective) (by
    intro x
    obtain ⟨k, hk⟩ := hl.spans x
    exact ⟨k+1, by rw [pow_succ', mul_smul]; exact h.smul_mem hk⟩)

end IsModification

/-- §2.1: classification of downward modifications as lattices. -/
def downward (H : Leg z π) (hl : IsLattice z n L) (r : ℕ) :
    QuotientPoint B (Change π L) r ≃
      { M // IsLattice z n M ∧ IsModification z π r L M } where
  toFun x := ⟨modify x, (isModification_modify x H).isLattice H hl, isModification_modify x H⟩
  invFun y := y.2.2.point
  left_inv x := point_modify x H
  right_inv y := Subtype.ext (y.2.2.modify_point H)

end OAI.NumberTheory.Langlands.LatticeModifications
