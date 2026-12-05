module
public import OAI.Yamabe.Dirac.LeviCivitaDef
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import OAI.Yamabe.Manifolds.Riemannian.TensorAlgebra
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Manifolds.Bundle.ParallelCurvature
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-!
# Levi-Civita compatibility and curvature
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  {rot : K →G (E ≃L[ℝ] E)}
  {P : Bundle X K} {A : Connection X K} {θ : Solder X E} {s : Set X} {x : X}

omit [LieGroup K] [FiniteDimensional ℝ E] in
/-- Metric regularity from solder regularity and orthogonal frame
action. -/
theorem rw_metric {n : ℕ∞} (ho : ∀ k e f, ⟪rot k e, rot k f⟫ = ⟪e,f⟫)
    (hθ : Solder.RegularWithin (P.push rot) n θ s x) :
    Riemannian.SmoothMetricWithin n θ.metric s x := by
  let : OrthogonalAction K E := ⟨rot, ho⟩
  exact Solder.RegularWithin.metric (P := P) hθ

variable [RegularModel X ⊤]

theorem LeviCivitaCompatibleWithin.inverse (hlc : LeviCivitaCompatibleWithin rot θ P A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    (hθ : Solder.RegularWithin (P.push rot) 1 θ s x) :
    ((P.push rot).hom (tangentBundle X)).covariantDerivativeWithin
      (VectorConnection.hom (Connection.push rot A) (θ.metric.leviCivitaWithin s))
      (fun y ↦ (θ y).inverse) s x = 0 := by
  have hQ : (P.push rot).frame x x = 1 := by change rot (P.frame x x) = _; rw [hP, map_one]
  unfold LeviCivitaCompatibleWithin at hlc
  refine DFunLike.ext _ _ fun z ↦ ?_
  rw [Bundle.covariantDerivativeWithin_inverse hx hs (tangentBundle_frame_self _) hQ hθ.smoothSectionWithin hθ.isInvertible, hlc]
  simp

/-- If A induces Levi-Civita, its curvature pushes to Riemann curvature. -/
theorem curvature_eq
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (ho : ∀ k e f, ⟪rot k e, rot k f⟫ = ⟪e,f⟫)
    (hP : P.RegularWithin 2 s x)
    (hθ : Solder.RegularWithin (P.push rot) 2 θ s x)
    (hA : P.SmoothConnectionWithin 1 A s x)
    (hlc : ∀ᶠ y in 𝓝[s] x, LeviCivitaCompatibleWithin rot θ P A s y)
    (u v w : F) :
    rot.dLie (P.curvatureWithin A s x ![u,v]) (θ x w) =
      θ x (θ.metric.curvatureWithin s x u v w) := by
  have htb : (tangentBundle X).Regular 2 := regular_tangentBundle_of_le X le_top
  have h := Bundle.curvatureWithin_parallel hx hs htb.regularWithin (hP.push rot)
    (Bundle.SmoothFiberMetricWithin.smoothConnectionWithin_leviCivitaWithin 1 (rw_metric ho hθ) hx hs)
    (hA.push rot hx hs (hP.of_le (by decide))) hθ.smoothSectionWithin hlc ![u,v] w
  rw [Bundle.curvatureWithin_push rot hx hs hP hA] at h
  rw [Riemannian.curvatureWithin_apply]
  exact h

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G] [OrthogonalAction G E]

/-- Levi-Civita compatibility tested after push to a structure group acting on
the frame. Pointwise. -/
theorem isLCW_of_push (hfull : OrthogonalAction.FullLieAction G E) (r : K →G G)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : (P.push r).RegularWithin 1 s x)
    (hθ : (P.push r).SmoothSolderWithin 1 θ s x)
    (hA : Connection.push r A x = Solder.leviCivitaWithin (P.push r) θ s x) :
    LeviCivitaCompatibleWithin ((OrthogonalAction.rot G E).comp r) θ P A s x := by
  unfold LeviCivitaCompatibleWithin
  rw [Connection.push_comp]
  have ha : Connection.push (OrthogonalAction.rot G E) (Connection.push r A) x =
      Connection.push (OrthogonalAction.rot G E) (Solder.leviCivitaWithin (P.push r) θ s) x :=
    congrArg ((OrthogonalAction.rot G E).dLie ∘L ·) hA
  refine Eq.trans ?_ (Solder.RegularWithin.leviCivitaWithin_parallel hθ hfull hx hs hP)
  refine Bundle.covariantDerivativeWithin_congr hx ?_ .rfl
  unfold VectorConnection.hom
  rw [ha]

/-- Global version from smooth data. -/
theorem leviCivitaCompatible_of_push (hfull : OrthogonalAction.FullLieAction G E) (r : K →G G)
    (hP : P.Regular ⊤)
    (hθ : (P.push r).SmoothSolder ⊤ θ)
    (hA : Connection.push r A = Solder.leviCivita (P.push r) θ) :
    LeviCivitaCompatible ((OrthogonalAction.rot G E).comp r) θ P A := by
  intro x
  exact isLCW_of_push hfull r (mem_univ x) uniqueDiffOnLeaves_univ
    ((Bundle.RegularWithin.of_le (hP x) le_top).push r) (Solder.RegularWithin.of_le (hθ x) le_top) (congrFun hA x)

end Yamabe.Dirac

end
end
end OAI
