module

public import OAI.NumberTheory.Langlands.Viz
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Navigation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AvatarProof

/-!
# Stable stage by returning the wire vector along the isometry
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.CategoryTheory
open ED ArithmeticIntersections Forms
open Arith (Signal)

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]
variable [Points.HeightAPI B.k] [B.R.Coherent]
variable [L.HasToSt] [L.StableHeight] [L.Stable] [L.Routes] [L.Zoom]
variable [Division.Laws] [PencilExtension.{0}] [Uncountable B.k]
variable [L.Stock] [L.Outlook] [L.Running]

attribute [local instance low] InnerProductSpace.complexToReal

public theorem stableStage_of_route
    (hs : ∀ a, L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a)
    (hc : L.hScalar.Calibration L.scalarHom) :
    L.Showcase := by
  let S := L.stableEquiv
  let v : Arith.EchoFn L.scalarHom L.height :=
    fun x => S.toLinearMap.toAddMonoidHom.comp (L.route x)
  have ker : Arith.Echo v := {
    inner := by
      intro _ _ _ _ hx hy p q
      exact congrArg Complex.re (S.inner_map_map _ _) |>.trans (L.route_echo.inner hx hy p q)
    bound := by
      intro A x hx p
      change ‖S _‖ ^ 2 ≤ _
      rw [S.norm_map]
      exact L.route_echo.bound hx p
    turn := by
      intro A x hx p
      change S (L.route x (Phi.i p)) = _
      rw [L.route_echo.turn hx p, map_smul]
      rfl
  }
  have tr : L.vPull v := by
    intro z
    refine ⟨trBetween z, ?_⟩
    intro A x hx
    refine ⟨hx.map (Zoom.trBeam z), fun p => ?_⟩
    exact (congrArg _ (route_tr hx z p)).trans (L.unStable_pull z _)
  have viz : L.vViz v := by
    intro X A ρ x hx p
    have eq : L.liftEnd X = L.plug X := AlgHom.ext fun _ =>
      KEnd.hom.injective ((L.hom_liftEnd _).trans (L.plug_hom _).symm)
    rw [eq]
    let p' : L.Port A := ⟨X, ρ⟩
    change L.toSt (L.unStable (L.route p'.signal p)) = p'.vector p
    rw [L.toSt_unStable, p'.eq_route hx]
  have fit : L.vFit v := vFit_of_echo ker
  obtain ⟨st, av⟩ := stableStage_of hs hc ker tr (viz.vEval fit)
  exact ⟨st, v, av, viz, fit⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
