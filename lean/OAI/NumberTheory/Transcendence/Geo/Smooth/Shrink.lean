module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Shrinking around a quasi-finite open

If a dense open consists of quasi-finite points, it contains the inverse
image of a dense open (under quasi-compactness hypotheses). In particular
we can find such an open in the étale locus whenever it is dense.
-/

public section

open CategoryTheory Topology TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X}

lemma EtaleAt.quasiFiniteAt (h : f.EtaleAt x) : f.QuasiFiniteAt x := by
  let := (f.mapOs x).toAlgebra
  have : Algebra.FormallyUnramified (Y.Os (f x)) (X.Os x) := h.formal.formallyUnramified
  have : Algebra.EssFiniteType (Y.Os (f x)) (X.Os x) := h.fpAt.essFiniteType
  exact inferInstanceAs (Algebra.QuasiFinite (Y.Os (f x)) (X.Os x))

lemma QuasiFiniteAt.specializes [LocallyOfFiniteType f] (h : f.QuasiFiniteAt x)
    {x' : X} (s : x ⤳ x') (e : f x = f x') : x = x' := by
  let a : f ⁻¹' {f x} := ⟨x, rfl⟩
  let b : f ⁻¹' {f x} := ⟨x', e.symm⟩
  let g := (f.fiberHomeo (f x)).symm
  have hc : IsClosed {g a} := (h.isClopen_singleton_asFiber f).isClosed
  have gb := (((subtype_specializes_iff a b).mpr s).map g.continuous).mem_closed hc rfl
  exact congrArg Subtype.val (g.injective gb).symm

open OAI.NumberTheory.Transcendence.Spectral

private lemma maximal {T : Type*} [TopologicalSpace T] [T0Space T]
    {x y : T} (hx : x ∈ genericPoints T) (h : y ⤳ x) : y = x :=
  (h.antisymm (specializes_iff_closure_subset.mpr
    (hx.2 isIrreducible_singleton.closure h.closure_subset))).eq

theorem shrink_quasiFinite [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (U : X.Opens) (hd : Dense (U : Set X)) (hc : IsCompact (U : Set X))
    (h : ∀ x ∈ U, f.QuasiFiniteAt x) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ f ⁻¹ᵁ V ≤ U := by
  have : SpectralSpace X := ⟨⟩
  have : SpectralSpace Y := ⟨⟩
  let Z := f '' (U : Set X)ᶜ
  refine ⟨⟨(closure Z)ᶜ, isClosed_closure.isOpen_compl⟩, ?_, fun x hx ↦ ?_⟩
  · apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := Y))).mono
    intro y hy bad
    have hZ : IsPatchClosed Z :=
      (isPatchClosed_of_isClosed U.isOpen.isClosed_compl).image f.isSpectralMap
    obtain ⟨_, ⟨x, hx, rfl⟩, s⟩ := hZ.mem_closure_iff.mp bad
    obtain ⟨x', hx', s'⟩ := (isPatchClosed_of_isOpen U.isOpen hc).mem_closure_iff.mp (hd x)
    have e := (maximal hy ((s'.map f.continuous).trans s)).trans (maximal hy s).symm
    exact hx ((h x' hx').specializes s' e ▸ hx')
  · by_contra hn
    exact hx (subset_closure (s := Z) ⟨x, hn, rfl⟩)

theorem shrink_etale [NoetherianSpace X] [NoetherianSpace Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hd : Dense {x | f.EtaleAt x}) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ ∀ x, f x ∈ V → f.EtaleAt x := by
  let U : X.Opens := ⟨{x | f.EtaleAt x}, isOpen_iff_mem_nhds.mpr fun _ ↦ EtaleAt.eventually⟩
  obtain ⟨V, hV, h⟩ := f.shrink_quasiFinite U hd (NoetherianSpace.isCompact _)
    (fun _ ↦ EtaleAt.quasiFiniteAt)
  exact ⟨V, hV, fun _ hx ↦ h hx⟩

end AlgebraicGeometry.Scheme.Hom
