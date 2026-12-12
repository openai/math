module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceFlat
import OAI.NumberTheory.Transcendence.Shared.Serre
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing

/-! # Tangent criterion -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

variable {X Y : Scheme.{0}}

open IsLocalRing Shared

private lemma etale {R S : Type} [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsLocalRing S] (g : R →+* S) [IsLocalHom g]
    (ft : g.EssFiniteType) (hu : g.FormallyUnramified) (hd : ringKrullDim R ≤ ringKrullDim S) :
    g.FormallyEtale := by
  let := g.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom g)
  have : Algebra.FormallyUnramified R S := hu
  have : Algebra.EssFiniteType R S := ft
  have := Algebra.EssFiniteType.isNoetherianRing R S
  have h : Ideal.map g (maximalIdeal R) = maximalIdeal S :=
    Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  have : IsRegularLocalRing S := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    refine le_trans ?_ hd
    rw [IsRegularLocalRing.dim_eq R, ← embeddingDim_eq_spanFinrank]
    exact_mod_cast embeddingDim_mono_of_le_map g h
  have : Module.Flat R S := by
    refine (CohenMacaulay.of_regular S).miracle g ?_
    rw [h, show ringKrullDim (S ⧸ maximalIdeal S) = 0 from
      ringKrullDim_eq_zero_of_field (ResidueField S), add_zero]
    exact hd
  have : Algebra.FormallyEtale (ResidueField R) (TensorProduct R (ResidueField R) S) :=
    .of_formallyUnramified_of_field _ _
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := R) (S := S)
  have : Algebra.FinitePresentation R (Algebra.adjoin R (s : Set S)) :=
    Algebra.FinitePresentation.of_finiteType.mp ((Subalgebra.fg_iff_finiteType _).mp ⟨s, rfl⟩)
  have : Algebra.FormallySmooth R S :=
    .of_formallySmooth_residueField_tensor (Submonoid.comap
      (algebraMap ↥(Algebra.adjoin R (s : Set S)) S) (IsUnit.submonoid S))
  change Algebra.FormallyEtale R S
  exact ⟨inferInstance, inferInstance⟩

/-- Tangent criterion over regular base, when dimensions suffice. -/
lemma etaleAt (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    {K : Type} [Field K] (x : X.pt K)
    (ht : Subsingleton (f.Tangent x))
    (hr : IsRegularLocalRing (Y.Os (f x.support)))
    (hd : Order.coheight (f x.support) ≤ Order.coheight x.support) :
    f.EtaleAt x.support := by
  have ft := (f.fpAt x.support).essFiniteType
  exact ⟨f.fpAt _, etale _ ft ((Scheme.Hom.formallyUnramified_iff_subsingleton_tangent x ft).mpr ht)
    (by rw [dim_os, dim_os]; exact_mod_cast hd)⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
