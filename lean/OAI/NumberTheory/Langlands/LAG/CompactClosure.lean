module

public import OAI.NumberTheory.Langlands.LAG.CompactAPI
import OAI.NumberTheory.Langlands.LAG.PolarForm
import OAI.NumberTheory.Langlands.LAG.Test.Detector
import OAI.NumberTheory.Langlands.LAG.GL
import OAI.NumberTheory.Langlands.LAG.Char
import OAI.NumberTheory.Langlands.Balance.Stability

noncomputable section
namespace OAI.NumberTheory.Langlands.LAG
open _root_.Matrix Module

variable {n V : Type} [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private abbrev basisUnits (b : Basis n ℂ V) :=
  Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv

private lemma basis_embed (b : Basis n ℂ V) : CoordEmbedding ℂ (basisUnits b) := by
  refine CoordEmbedding.of_leftInverse ?_ ?_ (basisUnits b).symm_apply_apply
  · apply (regular_units_hom_iff (k := ℂ) (basisUnits b).toMonoidHom).mpr
    exact (regular_toMatrix b).comp regular_id.units_val
  · apply (regular_units_hom_iff (k := ℂ) (basisUnits b).symm.toMonoidHom).mpr
    change Regular ℂ (fun x : (Matrix n n ℂ)ˣ => Matrix.toLin b b x.val)
    rw [regular_linearMap_iff_basis b]
    intro i p
    simp only [Matrix.toLin_self, map_sum, map_smul, smul_eq_mul]
    apply regular_finset_sum
    intro j _
    exact (regular_id.units_val.matrix_elem _ _).mul regular_const

variable {A : Type} [Group A] [Coord ℂ A] [RegularGroup ℂ A] [Affine ℂ A]
  [TopologicalSpace A] [CompatibleTopology ℂ A]

private lemma close (f : A →* (Matrix n n ℂ)ˣ) (hf : CoordEmbedding ℂ f)
    (bal : ∀ X : Test n, ∃ p, X.Stable (fun a => p * f a * p⁻¹)) :
    ∃ K : Subgroup A, CompactForm K := by
  obtain ⟨X,hX⟩ := Test.detector hf.zClosed_range
  obtain ⟨p,hp⟩ := bal X
  let f' := ((MulAut.conj p).toMonoidHom).comp f
  have ce : CoordEmbedding ℂ (fun x => p * x * p⁻¹) :=
    .of_leftInverse (r := fun x => p⁻¹ * x * p)
      (by fun_prop) (by fun_prop) (fun x => by group)
  have he : CoordEmbedding ℂ f' := ce.comp hf
  refine ⟨_, he.compactForm ?_⟩
  intro a
  obtain ⟨b,hb⟩ := hX _ (hp.fits a)
  refine ⟨b, ?_⟩
  change p * f b * p⁻¹ = star (p * f a * p⁻¹)
  rw [hb]
  group

public theorem compactAPI : CompactAPI where
  exists_form := by
    rintro A _ _ _ _ _ _ ⟨V, hs, he⟩
    let b := finBasis ℂ V
    let f := (basisUnits b).toMonoidHom.comp V.ρ.asGroupHom
    have i : V.Iso (Balance.rep f) := V.iso_ofMatrix b
    refine close f ((basis_embed b).comp he) (fun X => ?_)
    exact Balance.exists_stable f (i.semisimple.mp hs) (MonoidHom.toHomUnits X.r)
      (fun x => Units.ext (X.star_eq x))

end OAI.NumberTheory.Langlands.LAG
