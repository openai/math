module

public import OAI.Yamabe.Manifolds.Solder.FrameConnection
import OAI.Yamabe.Manifolds.Bundle.ConnectionSlice
import OAI.Yamabe.Manifolds.BundleParametricSections
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
Metric and solder formulas with topological parameters.
-/

public section

namespace Yamabe.Manifolds
open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type*} [TopologicalSpace T]

namespace Riemannian

theorem leviCivitaWithin_slice (g : Riemannian (Param T × X)) (s : Set (Param T × X))
    (t : Param T) (x : X) :
    leviCivitaWithin g s (t,x) = leviCivitaWithin (X := X) (g ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold leviCivitaWithin
  rw [Bundle.covariantDerivativeWithin_slice, tangentBundle_param]
  rfl

theorem leviCivita_slice (g : Riemannian (Param T × X)) (t : Param T) (x : X) :
    leviCivita g (t,x) = leviCivita (X := X) (g ∘ Prod.mk t) x :=
  leviCivitaWithin_slice g univ t x

variable [FiniteDimensional ℝ E]

theorem curvatureWithin_slice (g : Riemannian (Param T × X)) (s : Set (Param T × X))
    (t : Param T) (x : X) :
    curvatureWithin g s (t,x) = curvatureWithin (X := X) (g ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  simp only [curvatureWithin, Bundle.curvatureWithin_slice, Function.comp_def, leviCivitaWithin_slice, tangentBundle_param]
  rfl

theorem curvature_slice (g : Riemannian (Param T × X)) (t : Param T) (x : X) :
    curvature g (t,x) = curvature (X := X) (g ∘ Prod.mk t) x :=
  curvatureWithin_slice g univ t x

theorem ricciWithin_slice (g : Riemannian (Param T × X)) (s : Set (Param T × X)) (t : Param T)
    (x : X) :
    ricciWithin g s (t,x) = ricciWithin (X := X) (g ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold ricciWithin
  rw [curvatureWithin_slice]
  rfl

theorem ricci_slice (g : Riemannian (Param T × X)) (t : Param T) (x : X) :
    ricci g (t,x) = ricci (X := X) (g ∘ Prod.mk t) x :=
  ricciWithin_slice g univ t x

theorem scalarWithin_slice (g : Riemannian (Param T × X)) (s : Set (Param T × X)) (t : Param T)
    (x : X) :
    scalarWithin g s (t,x) = scalarWithin (X := X) (g ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold scalarWithin
  rw [ricciWithin_slice]
  rfl

theorem scalar_slice (g : Riemannian (Param T × X)) (t : Param T) (x : X) :
    scalar g (t,x) = scalar (X := X) (g ∘ Prod.mk t) x :=
  scalarWithin_slice g univ t x

end Riemannian

namespace Solder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem vectorLeviCivitaWithin_slice (P : VectorBundle (Param T × X) V) (θ : Solder (Param T × X) V)
    (s : Set (Param T × X)) (t : Param T) (x : X) :
    vectorLeviCivitaWithin P θ s (t,x) =
      vectorLeviCivitaWithin (P.pull (Prod.mk t)) (θ ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  simp only [vectorLeviCivitaWithin, Bundle.covariantDerivativeWithin_slice, Function.comp_def, VectorConnection.hom, Riemannian.leviCivitaWithin_slice,
    tangentBundle_param]
  rfl

theorem vectorLeviCivita_slice (P : VectorBundle (Param T × X) V) (θ : Solder (Param T × X) V)
    (t : Param T) (x : X) :
    vectorLeviCivita P θ (t,x) = vectorLeviCivita (P.pull (Prod.mk t)) (θ ∘ Prod.mk t) x :=
  vectorLeviCivitaWithin_slice P θ univ t x

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [FiniteDimensional ℝ V] [OrthogonalAction G V]

theorem leviCivitaWithin_slice (P : Bundle (Param T × X) G) (θ : Solder (Param T × X) V)
    (s : Set (Param T × X)) (t : Param T) (x : X) :
    leviCivitaWithin P θ s (t,x) =
      leviCivitaWithin (P.pull (Prod.mk t)) (θ ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold leviCivitaWithin
  rw [vectorLeviCivitaWithin_slice]
  rfl

theorem leviCivita_slice (P : Bundle (Param T × X) G) (θ : Solder (Param T × X) V) (t : Param T)
    (x : X) :
    leviCivita P θ (t,x) = leviCivita (P.pull (Prod.mk t)) (θ ∘ Prod.mk t) x :=
  leviCivitaWithin_slice P θ univ t x

end Solder

/-! ## Regularity -/

variable {s : Set (Param T × X)} {n : ℕ∞} {t : Param T} {x : X}

private theorem smoothSectionWithin_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorBundle (Param T × X) V} {f : (Param T × X) → V}
    (h : P.SmoothSectionWithin n f s (t,x)) :
    (P.pull (Prod.mk t)).SmoothSectionWithin n (f ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold Bundle.SmoothSectionWithin at *
  exact h.comp (f := Prod.mk t) (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h)

omit [Space X] in
private theorem nhdsWithin_slice :
    Tendsto (Prod.mk t) (𝓝[insert x (Prod.mk t ⁻¹' s)] x)
      (𝓝[insert (t,x) s] (t,x)) := by
  apply (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
  rintro _ (rfl | h)
  · exact Or.inl rfl
  · exact Or.inr h

private theorem smoothFiberMetricWithin_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorBundle (Param T × X) V} {g : Param T × X → Gram V}
    (h : P.SmoothFiberMetricWithin n g s (t,x)) :
    (P.pull (Prod.mk t)).SmoothFiberMetricWithin n (g ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x :=
  ⟨smoothSectionWithin_slice (P := P.gram) h.1, nhdsWithin_slice.eventually h.2⟩

namespace Riemannian

variable {g : Riemannian (Param T × X)}

theorem SmoothMetricWithin.slice (h : SmoothMetricWithin n g s (t,x)) :
    SmoothMetricWithin n (X := X) (g ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold SmoothMetricWithin at h
  rw [tangentBundle_param] at h
  exact smoothFiberMetricWithin_slice (P := (tangentBundle X).pull Prod.snd) h

theorem SmoothMetricAt.slice (h : SmoothMetricAt n g (t,x)) :
    SmoothMetricAt n (X := X) (g ∘ Prod.mk t) x :=
  SmoothMetricWithin.slice (s := univ) h

theorem SmoothMetricOn.slice (h : SmoothMetricOn n g s) (t : Param T) :
    SmoothMetricOn n (X := X) (g ∘ Prod.mk t) (Prod.mk t ⁻¹' s) :=
  fun _ hx => SmoothMetricWithin.slice (h _ hx)

theorem SmoothMetric.slice (h : SmoothMetric n g) (t : Param T) :
    SmoothMetric n (X := X) (g ∘ Prod.mk t) :=
  fun _ => SmoothMetricWithin.slice (s := univ) (h _)

end Riemannian

namespace Solder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : VectorBundle (Param T × X) V} {θ : Solder (Param T × X) V}

theorem RegularWithin.slice (h : RegularWithin P n θ s (t,x)) :
    RegularWithin (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold RegularWithin at h
  rw [tangentBundle_param] at h
  exact ⟨smoothSectionWithin_slice (P := ((tangentBundle X).pull Prod.snd).hom P) h.1, nhdsWithin_slice.eventually h.2⟩

theorem RegularAt.slice (h : RegularAt P n θ (t,x)) :
    RegularAt (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) x :=
  RegularWithin.slice (s := univ) h

theorem RegularOn.slice (h : RegularOn P n θ s) (t : Param T) :
    RegularOn (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) (Prod.mk t ⁻¹' s) :=
  fun _ hx => RegularWithin.slice (h _ hx)

theorem Regular.slice (h : Regular P n θ) (t : Param T) :
    Regular (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) :=
  fun _ => RegularWithin.slice (s := univ) (h _)

end Solder

namespace Bundle

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [OrthogonalAction G V]
  {P : Bundle (Param T × X) G} {θ : Solder (Param T × X) V}

theorem SmoothSolderWithin.slice (h : SmoothSolderWithin P n θ s (t,x)) :
    SmoothSolderWithin (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  exact Solder.RegularWithin.slice (P := P.push (OrthogonalAction.rot G V)) h

theorem SmoothSolderAt.slice (h : SmoothSolderAt P n θ (t,x)) :
    SmoothSolderAt (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) x :=
  SmoothSolderWithin.slice (s := univ) h

theorem SmoothSolderOn.slice (h : SmoothSolderOn P n θ s) (t : Param T) :
    SmoothSolderOn (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) (Prod.mk t ⁻¹' s) :=
  fun _ hx => SmoothSolderWithin.slice (h _ hx)

theorem SmoothSolder.slice (h : SmoothSolder P n θ) (t : Param T) :
    SmoothSolder (P.pull (Prod.mk t)) n (θ ∘ Prod.mk t) :=
  fun _ => SmoothSolderWithin.slice (s := univ) (h _)

end Bundle

end Yamabe.Manifolds

end

end OAI
