module

public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec
public import OAI.NumberTheory.Transcendence.Deep.Frob.Pass
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Universally free relative cohomology

Predicate `LogFam.Uniform` on a diagram, cell, and scalars from
a morphism to Sp R. Relative log de Rham cohomology is finite free
and satisfies base change in every degree.

Also convenience lemmas on `LogFam.hcell` from `CohFacts`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory

attribute [local irreducible] DiffSpace.derived space Map.space spaceScalar

variable {J : Type} [SmallCategory J] {R : Type} [CommRing R]

/-- Universally free cohomology, with scalars from a morphism of bases
(typically affine with `s` an isomorphism). -/
structure Uniform {S : LogSch} (X : J ⥤ LogFam S) (s : S.X ⟶ Sp R) (c : Cell J) : Prop where
  finite (i : ℤ) : letI := drScalar X s.spSections; Module.Finite R (hcell X c i)
  free (i : ℤ) : letI := drScalar X s.spSections; Module.Free R (hcell X c i)
  isBC {K : Type} [CommRing K] {T : LogSch} (t : T.X ⟶ Sp K) [IsIso t]
    (σ : R →+* K) {u : T ⟶ S} {Y : J ⥤ LogFam T} {f : DMap Y X u}
    (bc : f.IsBC) (square : u.hom ≫ s = t ≫ Sp.map σ) (i : ℤ) :
    letI := drScalar X s.spSections
    letI := drScalar Y t.spSections
    OAI.NumberTheory.Transcendence.IsBC σ (f.hcell c i)

variable {K L : Type} [CommRing K] [CommRing L]
variable {S T : LogSch} {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T}
variable {s : S.X ⟶ Sp R} {c : Cell J} {i : ℤ} {I : Type}

namespace Uniform

variable (h : Uniform X s c)
include h

lemma frame :
    letI := drScalar X s.spSections
    ∀ b : Module.Basis I R (hcell X c i), IsFrame b := by
  let := drScalar X s.spSections
  intro b K _ P hP u Y f bc
  let := drScalar Y (LogSch.spScalars K)
  have z := h.isBC (𝟙 (Sp K)) (Sp.pre (u.hom ≫ s)) bc (by rw [Sp.map_pre, Category.id_comp]) i
  exact ⟨z.basis b, z.basis_apply b⟩

lemma baseChange (t : T.X ⟶ Sp K) [IsIso t]
    {u : T ⟶ S} {f : DMap Y X u} (bc : f.IsBC) :
    Uniform Y t c := by
  let σ := Sp.pre (inv t ≫ u.hom ≫ s)
  have square : u.hom ≫ s = t ≫ Sp.map σ := by simp [σ]
  let := drScalar X s.spSections
  let := drScalar Y t.spSections
  have z := h.isBC t σ bc square
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have := h.finite i
    exact (z i).finite
  · have := h.free i
    exact Module.Free.of_basis ((z i).basis (Module.Free.chooseBasis R _))
  · intro L _ U b _ τ v Z g bg sq i
    let := drScalar Z b.spSections
    have w := h.isBC b (τ.comp σ) (bc.comp bg)
      (by rw [LogSch.comp_hom, Category.assoc, square, ← Category.assoc, sq,
        Category.assoc, Sp.map_comp]) i
    rw [DMap.hcell_comp] at w
    let l : hcell Y c i →ₛₗ[τ] hcell Z c i :=
      ⟨(g.hcell c i).toAddHom, g.hcell_smul τ (v.mapSec_spScalars τ sq) c i⟩
    exact (z i).of_comp l w

end Uniform

structure Solid (X : J ⥤ LogFam S) : Prop where
  proj (j : J) : IsProjective (X.obj j).π.hom
  flat (j : J) : (X.obj j).FlatFamily

namespace Solid

variable (h : Solid X)

include h

lemma adm (j : J) : (X.obj j).Admissible := (h.flat j).admissible

lemma sft (j : J) : IsSFT (X.obj j).π.hom := by
  have := h.proj j
  have := IsProjective.isProper (X.obj j).π.hom
  constructor

variable (s) [IsIso s] (c) [CohFacts]

lemma finite [IsNoetherianRing R] (i : ℤ) :
    letI := drScalar X s.spSections
    Module.Finite R (hcell X c i) :=
  (CohFacts.finite s c h.proj h.adm).2.2 i

include s in
lemma bounded [IsNoetherianRing R] :
    (c.coh (DR X)).HBoundedBelow ∧ (c.coh (DR X)).HBoundedAbove :=
  ⟨(CohFacts.finite s c h.proj h.adm).1, (CohFacts.finite s c h.proj h.adm).2.1⟩

lemma bc (t : T.X ⟶ Sp K) [IsIso t] (σ : R →+* K)
    {u : T ⟶ S} {f : DMap Y X u} (b : f.IsBC)
    (square : u.hom ≫ s = t ≫ Sp.map σ) :
    letI := drScalar X s.spSections
    letI := drScalar Y t.spSections
    (σ.Flat ∨ ∀ i, Module.Flat R (hcell X c i)) →
      ∀ i, IsBC σ (f.hcell c i) := fun hf =>
  letI := drScalar X s.spSections
  letI := drScalar Y t.spSections
  (CohFacts.hbc σ s t c h.adm h.sft b square (hf.imp_right fun w => ⟨h.flat,w⟩)).isBC

lemma uniform [IsNoetherianRing R] :
    letI := drScalar X s.spSections
    (∀ i, Module.Free R (hcell X c i)) → Uniform X s c := by
  let := drScalar X s.spSections
  intro hf
  exact ⟨h.finite s c, hf, fun t _ σ _ _ _ b square =>
    h.bc s c t σ b square (Or.inr fun _ => inferInstance)⟩

end Solid
end OAI.NumberTheory.Transcendence.LogFam
