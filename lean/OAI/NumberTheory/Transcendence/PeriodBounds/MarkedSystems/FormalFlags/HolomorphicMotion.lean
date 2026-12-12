module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ArcMotion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates

/-!
# Holomorphic motion on an algebraic arc

Additional calibration to Wake: `walk` is holomorphic, in
the sense of marking spaces. With Steps this makes it an analytic
identification as germs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Filter
open scoped _root_.Topology

class Ripple : Prop where
  glass_walk {H : Hall} (S : PointedArc H) :
    ∀ᶠ a in 𝓝 (H.zero, (0 : ℂ)),
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        (x : E) (u : E → H.Mark) (v : E → ℂ),
        (u x, v x) = a → Glass u x → AnalyticAt ℂ v x →
        Glass (fun y => S.walk (u y) (v y)) x

namespace PointedArc

variable {H : Hall}

lemma glass_walk_zero [Ripple] (S : PointedArc H) :
    Glass (S.walk H.zero) 0 :=
  (Ripple.glass_walk S).self_of_nhds ℂ 0 (fun _ => H.zero) id rfl
    ⟨continuousAt_const, fun _ => analyticAt_const⟩ analyticAt_id

lemma walk_zero [Wake] (S : PointedArc H) (x : H.Mark) :
    S.walk x 0 = S.sect.lift x :=
  (Wake.steps S).zero _

lemma walk_anchor [Wake] (S : PointedArc H) :
    S.walk H.zero 0 = S.J.zero :=
  (S.walk_zero H.zero).trans S.sect_pted

lemma tendsto_walk [Wake] (S : PointedArc H) :
    Tendsto (Function.uncurry S.walk) (𝓝 (H.zero, 0)) (𝓝 S.J.zero) := by
  rw [← S.walk_anchor]
  exact (Wake.steps S).near.self_of_nhds.1

lemma eventually_walk_eval [Wake] (S : PointedArc H) :
    ∀ᶠ a in 𝓝 (H.zero, (0 : ℂ)),
      (S.J.eval (S.walk a.1 a.2)).comp S.base.ψ = H.eval a.1 ∧
      S.J.eval (S.walk a.1 a.2) S.tip = a.2 := by
  filter_upwards [(Wake.steps S).near] with a ha
  refine ⟨?_, ha.2.2⟩
  rw [← S.base.eval_lift, ha.2.1]

lemma Amplifies.walk [Wake] {H' : Hall} {S : PointedArc H} {T : PointedArc H'}
    {p : Pass H' H} (a : S.Amplifies T p) (pt : a.g.Pointed) :
    ∀ᶠ x in 𝓝 (H'.zero, (0 : ℂ)),
      a.g.lift (T.walk x.1 x.2) = S.walk (p.lift x.1) x.2 := by
  have h : Tendsto (fun x => a.g.lift (T.walk x.1 x.2)) (𝓝 (H'.zero, 0)) (𝓝 S.J.zero) := by
    rw [← pt]
    exact (a.g.lift.continuous.tendsto _).comp T.tendsto_walk
  filter_upwards [h.eventually (Wake.steps S).left, (Wake.steps T).near] with x left near
  conv at left =>
    lhs
    congr
    · change (S.base.comp a.g).lift _
      rw [a.base, Pass.comp_lift, ContinuousMap.comp_apply, near.2.1]
    · rw [a.g.loc_lift, Hom.pt_apply, a.tip, near.2.2]
  exact left.symm

end PointedArc

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
