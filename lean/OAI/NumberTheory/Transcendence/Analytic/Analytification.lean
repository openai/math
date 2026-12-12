module

public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.StalkQuot
public import OAI.NumberTheory.Transcendence.Geo.An.Affine
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Identification guide: analytification

We collect here some key corroborations.
-/

public section
noncomputable section

open AlgebraicGeometry Scheme Hom CategoryTheory Limits
open Topology TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Analytic.Actual

variable {X Y S : Scheme.{0}} {π : X ⟶ S} {ρ : Y ⟶ S}

theorem opens (f : X ⟶ Y) [IsOpenImmersion f] (w : f ≫ ρ = π) (s : S.pt ℂ) :
    IsOpenEmbedding (f.an (s := s) w) ∧
    Set.range (f.an w) = ρ.anSupport s ⁻¹' Set.range f ∧
    ∀ x : π.An s, Function.Bijective ((f.mapASheaf w).stalk x) :=
  ⟨f.isOpenEmbedding_an w, f.range_an_support w, f.mapASheaf_bijective_open w⟩

theorem closed (f : X ⟶ Y) [IsClosedImmersion f] (w : f ≫ ρ = π) (s : S.pt ℂ) :
    IsClosedEmbedding (f.an (s := s) w) ∧
    Set.range (f.an w) = ρ.anSupport s ⁻¹' Set.range f ∧
    ∀ x : π.An s, Function.Surjective ((f.mapASheaf w).stalk x) ∧
      RingHom.ker ((f.mapASheaf w).stalk x) =
        (RingHom.ker (f.mapOs x.1.support)).map (ρ.anOs (f.an w x)) := by
  refine ⟨f.isClosedEmbedding_an w, f.range_an_support w, fun x => ?_⟩
  rw [anMapOs_stalk]
  have h := SurjectiveOnStalks.stalkMap_surjective f x.1.support
  exact ⟨f.anMapOs_surjective w x h, f.anMapOs_ker w x h⟩

theorem manifold (π : X ⟶ S) [Smooth π] (s : S.pt ℂ) :
    CManifold (π.An s) ∧
    ∀ x, Function.Bijective ((π.anHol s).stalk x) :=
  ⟨inferInstance, π.bijective_anHol⟩

theorem affineCoordinates (n : Type) (s : S.pt ℂ) :
    (∀ x, HolAt (AffineSpace.anHomeomorph n s) x) ∧
    (∀ v, HolAt (AffineSpace.anHomeomorph n s).symm v) :=
  ⟨fun _ => AffineSpace.regAt_anHomeomorph _, AffineSpace.regAt_anHomeomorph_symm s⟩

/-- On a smooth scheme in affine space, holomorphic functions are those
locally given in ambient coordinates by ordinary complex-analytic functions. -/
theorem holAmbient {n : Type} [Fintype n] [Smooth π]
    (i : X ⟶ 𝔸(n; S)) [IsImmersion i] (w : i ≫ (𝔸(n; S) ↘ S) = π)
    {s : S.pt ℂ} (x : π.An s) (u : π.An s → ℂ) :
    let v := AffineSpace.anHomeomorph n s ∘ i.an w
    HolAt u x ↔ ∃ g, AnalyticAt ℂ g (v x) ∧ g ∘ v =ᶠ[𝓝 x] u := by
  intro v
  obtain ⟨h, h'⟩ := affineCoordinates n s
  have hv : HolEmbedding v := (HolEmbedding.ofHomeomorph _ h h').comp (i.holEmbedding_an w)
  constructor
  · intro hu
    obtain ⟨r, hr, e⟩ := (hv.holImmersion x).exists_retract
    have hu' : HolAt u (r (v x)) := by
      have : r (v x) = x := e.self_of_nhds
      rwa [this]
    exact ⟨u ∘ r, holAt_iff.mp (hu'.comp hr), e.fun_comp u⟩
  · rintro ⟨g, hg, e⟩
    exact ((holAt_iff.mpr hg).comp (hv.holAt x)).congr e

theorem hasAmbient (π : X ⟶ S) [LocallyOfFiniteType π] [IsAffine X] [IsAffine S] :
    ∃ (n : Type) (_ : Finite n) (i : X ⟶ 𝔸(n; S)),
      i ≫ 𝔸(n; S) ↘ S = π ∧ IsClosedImmersion i :=
  exists_isClosedImmersion_affineSpace π

private lemma second_affine (π : X ⟶ S) [LocallyOfFiniteType π]
    [IsAffine X] [IsAffine S] (s : S.pt ℂ) :
    SecondCountableTopology (π.An s) := by
  obtain ⟨n, hn, i, w, hi⟩ := hasAmbient π
  exact ((AffineSpace.anHomeomorph n s).isEmbedding.comp
    (i.isEmbedding_an w)).secondCountableTopology

private lemma second_base (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π]
    [IsAffine S] (s : S.pt ℂ) :
    SecondCountableTopology (π.An s) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  let c := X.affineCover.finiteSubcover
  let U (i : c.I₀) : Set (π.An s) := Set.range ((c.f i).an rfl)
  have (i : c.I₀) : SecondCountableTopology (U i) := by
    have := second_affine (c.f i ≫ π) s
    exact ((c.f i).isEmbedding_an rfl).toHomeomorph.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := U)
    (fun i => ((c.f i).isOpenEmbedding_an rfl).isOpen_range) (Set.eq_univ_of_forall fun x => ?_)
  obtain ⟨i, hi⟩ := c.exists_eq x.1.support
  exact Set.mem_iUnion.mpr ⟨i, by unfold U; rw [range_an_support]; exact hi⟩

theorem second (π : X ⟶ S) [LocallyOfFiniteType π] [QuasiCompact π] (s : S.pt ℂ) :
    SecondCountableTopology (π.An s) := by
  let t : (Sp ℂ).pt ℂ := ⟨𝟙 _⟩
  have := second_base (pullback.snd π s.hom) t
  have e : s.hom.pt t = s := Scheme.pt.ext (Category.id_comp _)
  exact ((IsPullback.of_hasPullback π s.hom).anHomeomorph e).symm.secondCountableTopology

theorem hausdorff (π : X ⟶ S) [IsSeparated π] (s : S.pt ℂ) :
    T2Space (π.An s) := inferInstance

end OAI.NumberTheory.Transcendence.Analytic.Actual
