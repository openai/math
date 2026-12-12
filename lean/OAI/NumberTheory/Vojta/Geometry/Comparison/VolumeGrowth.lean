module

public import OAI.NumberTheory.Vojta.Geometry.Comparison.VolumeCriterion
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Geometry.LineBundle.InvertibleSheaves

/-! # Bridge on bigness: proof -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
variable (π : X ⟶ Sp k) (L : X.Line)

open Bridge

private lemma eqv :
    letI := globalModule π L; letI := π.spFn.toAlgebra
    Nonempty (Γ(sheaf L, ⊤) ≃ₗ[k] Volume.sections π L) := by
  let := globalModule π L
  let := π.spFn.toAlgebra
  let f := Line.sections L
  let g : Γ(sheaf L, ⊤) →ₗ[k] Volume.sections π L :=
    { toFun := fun s => ⟨_, (f s).val, (f s).property, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a s => Subtype.ext (by
        change X.germOs ⊤ (genericPoint X) trivial (π.appTop (Sp.global a)) *
          (f s).val (genericPoint X) = π.spCoord a (genericPoint X) * (f s).val (genericPoint X)
        erw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
          Scheme.Hom.mapOs_germOs]; rfl) }
  refine ⟨LinearEquiv.ofBijective g ⟨fun {s t} eq =>
    f.injective (Subtype.ext ((f s).property.eq_of_atGen_eq (f t).property
      (congrArg Subtype.val eq))), ?_⟩⟩
  rintro ⟨_, u, hu, rfl⟩
  obtain ⟨s, e⟩ := f.surjective ⟨u, hu⟩
  exact ⟨s, Subtype.ext (congrArg (fun x => X.atGen x.val) e)⟩

private lemma compare : h0 π L = Volume.h0 π L :=
  letI := globalModule π L
  letI := π.spFn.toAlgebra
  (eqv π L).some.finrank_eq

public theorem volumeSpec : VolumeSpec := by
  intro k _ _ X _ π _ L
  constructor
  · let := globalModule π L
    let := π.spFn.toAlgebra
    have := Volume.finite_sections π L
    exact Module.Finite.equiv (eqv π L).some.symm
  · rw [compare, Volume.eff_iff π L]
  · refine ⟨_, Volume.coe_dim π, ?_, ?_⟩
    · simp only [compare]
      exact Volume.big_iff_volume π L
    · simp only [compare]
      exact Volume.volume_of_big π L

end OAI.NumberTheory.Vojta.Geometry
