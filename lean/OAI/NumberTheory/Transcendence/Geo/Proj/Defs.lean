module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective space as a scheme: definitions

Foundations used e.g. in reductions to smooth projective varieties for paper 1.

* `PSpace`: projective space over ℤ, with structural map proper
* `IsProjective`, `IsQuasiProjective`: strong versions, with global embedding

Consequences such as `IsProjective.isProper` are explicit theorems, not global
instances, to limit typeclass search impact. The scheme definitions are in
universe 0 like the geometric statements elsewhere in this project.
-/

public section

open CategoryTheory Limits
noncomputable section

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Absolute projective space with coordinates indexed by `ι`. -/
@[expose] def PSpace (ι : Type) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule ι ℤ)

theorem PSpace.eq_proj (ι : Type) :
    PSpace ι = Proj (MvPolynomial.homogeneousSubmodule ι ℤ) := by rfl

variable {X S : Scheme.{0}}

section
variable (ι : Type) [Finite ι]
variable (R : Type) [CommRing R]
local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R

private theorem proper_aux :
    IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
  let : IsScalarTower R (𝒜 0) (MvPolynomial ι R) :=
    IsScalarTower.of_algebraMap_eq' (R := R) (S := 𝒜 0) (A := MvPolynomial ι R) (by ext; rfl)
  let : Algebra.FiniteType (𝒜 0) (MvPolynomial ι R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
    apply IsClosedImmersion.spec_of_surjective
    change Function.Surjective (algebraMap R (𝒜 0))
    rintro ⟨p, hp⟩
    rw [MvPolynomial.homogeneousSubmodule_zero] at hp
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp hp
    exact ⟨n, Subtype.ext hn⟩
  infer_instance

instance : IsProper (terminal.from (PSpace ι)) := by
  rw [PSpace.eq_proj]
  suffices ∀ (f : Proj (MvPolynomial.homogeneousSubmodule ι ℤ) ⟶ Spec (.of ℤ)),
      IsProper f → IsProper (terminal.from _) from this _ (proper_aux ι ℤ)
  intro f hf
  rw [Subsingleton.elim (terminal.from _) (f ≫
    (specZIsTerminal.uniqueUpToIso terminalIsTerminal).hom)]
  infer_instance

instance : IsProper (prod.fst : S ⨯ PSpace ι ⟶ S) :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasBinaryProduct' _ _).flip (by infer_instance)
end

/-- Projectivity in the strong sense, with a global projective embedding
in a *trivial* projective space of finite dimension (over the target).
This is the usual notion for affine target. -/
class IsProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsClosedImmersion (prod.lift f g)

/-- Quasi-projectivity in the strong sense, using a trivial projective space
as in `IsProjective`. Includes a quasi-compactness condition. -/
class IsQuasiProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsImmersion (prod.lift f g)
  quasiCompact : QuasiCompact f

variable (f : X ⟶ S)

theorem IsProjective.isProper [IsProjective f] : IsProper f := by
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem IsProjective.isQuasiProjective [IsProjective f] : IsQuasiProjective f := by
  have := IsProjective.isProper f
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  exact ⟨⟨ι, ‹_›, g, inferInstance⟩, inferInstance⟩

theorem IsQuasiProjective.isSeparated [IsQuasiProjective f] : IsSeparated f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem IsQuasiProjective.locallyOfFiniteType [IsQuasiProjective f] : LocallyOfFiniteType f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem isProjective_iff :
    IsProjective f ↔ IsQuasiProjective f ∧ IsProper f := by
  constructor
  · intro h
    exact ⟨IsProjective.isQuasiProjective f, IsProjective.isProper f⟩
  · rintro ⟨h, _⟩
    obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
    have : IsProper (prod.lift f g) :=
      (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
    exact ⟨ι, ‹_›, g, ⟨⟨(prod.lift f g).isEmbedding, (prod.lift f g).isClosedMap.isClosed_range⟩⟩⟩

end AlgebraicGeometry
