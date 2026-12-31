module

public import OAI.NumberTheory.Langlands.ShadeReplay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EchoLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus.Plate
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Beacon replay -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory DG Probe Lab Supply PIT

namespace PIT.Abacus.Valid

variable {I D ι σ : Type} [AddCommGroup D] {M : Machine I}
  [Finite σ] {d : σ → ℕ} {a : Abacus M D (Line ℚ d)}
  {B : Playbill M D ι} {G : Graph} {r} {s : Stencil σ ι}

theorem restrict (h : a.Valid B s r (.id _)) (f : G.Map B.seeds) :
    a.Valid B s r f :=
  ⟨h.toPlaced.pre f,h.calibrated⟩

end PIT.Abacus.Valid

namespace Emission.Years

variable [Serre.Available.{0}] {I J : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
  {x : Years K S} {U : UFrame I} {V : UFrame J} {f : V.Reindex U}
  {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}
  {σ : Type} [Finite σ] {d : σ → ℕ}

theorem Grown.glow [Bare.Hand] (h : x.Grown U p s F m)
    {a : Abacus (x.machine m) Idle (Line ℚ d)} {t : Stencil σ F} {r}
    (v : a.Valid ((x.stage U).bill F m) t r (.id _)) (u j)
    (k : (a.roll ((x.stage U).bill F m)).live u j) :
    (x.viewer m).glowOk U (a.plate ((x.stage U).bill F m) u j).box :=
  let ⟨_,A⟩ := h
  A.clearView.capped _ (v.toPlaced.valuable A.setup v.calibrated.accepts
    A.aboard.pad A.basic.heading (x := u) k)


section glow

variable [Bare.Hand] (h : x.Grown U p s F m)
  (f : V.Reindex U)
  {a : Abacus (x.machine m) Idle (Line ℚ d)} {t : Stencil σ F} {r}
  (v : a.Valid ((x.stage U).bill F m) t r (.id _))
include h v

def Grown.echoMatch :
    ((((a.retake f).roll (((x.pull f).stage V).bill F (m.pull f)))).pre
      ((x.reprise f F m).seeds F.plainHead.eff)).Match
      ((a.roll ((x.stage U).bill F m)).post ((x.viewer m).echoAF f).inRoll) :=
  a.encoreView f (x.reprise f F m) F.plainHead (x.viewer m)
    ((x.stage U).bill F m) (((x.pull f).stage V).bill F (m.pull f)) (h.glow v)

theorem Grown.fair :
    Roll.Faired ((x.stage U).bill F m).reader.heart
      (((x.pull f).stage V).bill F (m.pull f)).reader.heart
      (a.roll ((x.stage U).bill F m))
      (((a.retake f).roll (((x.pull f).stage V).bill F (m.pull f))).pre
        ((x.reprise f F m).seeds F.plainHead.eff)) r r 1 := by
  rw [show (1:ℝ) = r*1/r by rw [mul_one,div_self v.pos.ne']]
  exact Roll.Faired.along (A := (x.viewer m).echoAF f) (f.ranked_scales _) one_pos
    (h.echoMatch f v)
end glow


variable [Forge.DialLaw]

theorem Again.anchor (h : x.Again f p s F m) :
    ((x.anchor p s F m).retake f).Valid
      (((x.pull f).stage V).bill F (m.pull f)) (F.window F) 1 (.id _) := by
  rw [←anchor_pull f]
  exact h.tgt.choose_spec.anchor

theorem Again.beacon [Encodable σ] (h : x.Again f p s F m)
    {L : Daylot σ} (g : L.Ok F s) :
    ((x.beacon p L F m).retake f).Valid
      (((x.pull f).stage V).bill F (m.pull f)) (L.stencil F) 1 (.id _) := by
  rw [←beacon_pull L f]
  exact h.tgt.choose_spec.beacon g

-- Control projection unfolding.
set_option backward.isDefEq.lazyProjDelta false in
theorem Again.echo [Bare.Hand] [ZenithLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]
    (h : x.Again f p s F m) (c) :
    (x.scene U F m).Points c ((x.pull f).venue V c F (m.pull f)) (.id _)
      (x.recast c f F m) 1 ((bareDepot K c).echo x f F m) := by
  have src := ZenithLaw.polished h.src.choose_spec
  have tgt := ZenithLaw.polished h.tgt.choose_spec
  have a := h.src.choose_spec.anchor
  let e := (x.reprise f F m).seeds F.plainHead.eff
  have link : Nonempty (TillLink ((x.stage U).bill F m)
      (((x.pull f).stage V).bill F (m.pull f)) e F.cone (.id _) 1) := by
    rw [←F.route_self]
    exact ⟨TillLink.pane a (h.anchor.restrict _) src.toProduction.toStocked rfl (h.src.fair _ a)⟩
  have e : (bareDepot K c).echo x f F m = x.again c f F m := withTarget_eq _
  rw [e]
  exact link.some.points src tgt c c (Chart.admits _ (Route.enters_id _)) le_rfl

end Emission.Years
end OAI.NumberTheory.Langlands.LatticeModifications
