module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Helm
public import OAI.NumberTheory.Langlands.OrdersVisible
import OAI.NumberTheory.Langlands.FundamentalCurve.Route
import OAI.NumberTheory.Langlands.FundamentalCurve.SeeMap

/-!
# Helm construction
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running]
open scoped BenchKit
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
variable {X : L.Spool}

open Pairing

lemma invites :
    Spool.Invites (cabin H w).m Subtype.val :=
  fun X d h =>
    ⟨X.tap id d,h.back,rfl⟩


lemma covers
    (s : L.game.SeesCurve L.score)
    [(L.groundKit H).meter.Regular] (v : (L.groundKit H).Valid) :
    (yRack H w.S).Covers (yDock H w) := by
  intro p hp n
  obtain ⟨a,ha,h⟩ := hp.exists_basic (Panel.ok _ v _)
  have q := s.powerSafe false true w.perm (p := p n) (t := w.support) ⟨a,ha,h n⟩
  exact ⟨⟨_, q PairIdx.two⟩,_,congrFun (yPose_covers (p n))⟩

variable [Pattern.CylRules L.ground.K]

lemma toll
    (port : L.game.Port L.score w)
    (hr : (yRack H w.S).Seeded) (hm : (cabin H w).m.Valid) :
    Spool.Toll (cabin H w).m Subtype.val w.graph (-w.graph) where
  invites := invites
  off j := j.prop
  lo0 := by rw [Bay.graph_zero]
  hi0 := by rw [Pi.neg_apply, Bay.graph_zero]; exact (neg_zero (G := w.Bill)).le
  bid l u e hp hq := by
    have a := stamp_token (yRack H w.S) (yDock H w) (u := u)
      l.pos (by rw [e]; exact invites l.tests.crafted)
      (fun _ hf _ k => port.loop (l.gate hr hf (by rwa [e] at k)) hp hq)
    exact ⟨a.1.bid hm,a.2.bid hm⟩


open ED Forms

public theorem helm [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
    [B.R.Spot] [L.WindowDepth] [L.arena.Rich] [L.wires.Compactifies]
    (s : L.game.SeesCurve L.score) (c : L.game.Chime L.score) (port : L.game.Port L.score w)
    {m : Metering (L.groundKit H)} (v : m.Valid) (f : Factory m) :
    Helm w m := by
  let := v.regular
  have hr : (yRack H w.S).Seeded := seed_yRack w.compact
  have l := f (yDock H w) _ port.law hr (covers s v.toValid)
  exact ⟨l,fun i => (cabin_brass i port hr).supplies c l.ready.market, toll port hr l.ready.market⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
