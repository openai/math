module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Launch
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Token
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Solo
public import OAI.NumberTheory.Langlands.Vent

/-!
# Unary dock: token criterion
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open Pairing HeckeLFunctions Align ArithmeticIntersections Arith ED Forms
open scoped CompactlySupported Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable [SecondCountableTopology T.K] [L.CoreScores] [L.Running]
variable {H : Harmonic L.ground.K}
local notation "Prof" => C_c(L.ground.Pt, ℝ)
local notation "ord" => L.game.xOrders L.score

abbrev xDock (L : T.Level) (H : Harmonic L.ground.K)
    (s : TopologicalSpace.Compacts L.ground.Pt) :=
  Dock.mk (H := H) (n := 1) (L.game.xOrders L.score) (L.game.origin _).data s

structure SoloRig (r : L.Rack H 1 Unit Unit)
    (s : TopologicalSpace.Compacts L.ground.Pt) : Prop where
  law : (ord).Law
  pose : r.pose () = 1
  seeded : r.Seeded
  supply (p q : Prof) : (r.booth (L.xDock H s)).Ready →
    (ord).Fits s p → (ord).Fits s q →
    (∀ x ∈ s, p x < q x) →
    ∃ (Y : L.Spool) (u : (Op Unit Y)ˣ),
      (r.booth (L.xDock H s)).m.Token u p ∧
      L.Trail Y.h Y.h (-(q : L.CompactPt → ℝ)) (KEnd.hom (u.val ()))

variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [Spot B.R] [L.WindowDepth]

theorem SoloRig.solo {m : Metering (L.groundKit H)} {r : L.Rack H 1 Unit Unit} {s}
    (h : SoloRig r s) (hf : Factory m) :
    Solo (r.booth (L.xDock H s)) m s := by
  have hc : r.Covers (L.xDock H s) := by
    intro p _ n
    refine ⟨(),p n 0,fun i => ?_⟩
    rw [show r.pose (r.pick ()) = _ from h.pose,Pi.one_apply,one_mul,Subsingleton.elim i 0]
  have hl := hf _ _ h.law h.seeded hc
  refine ⟨hl.ready.back,h.law,fun _ k => k,h.pose,?_,hl.tariff,?_,hl.transfers,
    fun hp he => hl.issue hp he⟩
  · change (L.groundKit H).weight (r.pose ()) = 1
    rw [h.pose, Kit.weight_one, Nat.cast_one]
  intro X x p q hx hp hq hs ht Z f he

  obtain ⟨Y,u,hu,ku⟩ := h.supply p q hl.ready hp hq hs
  apply hu.trade hl.ready.market (he.pos hx)
  refine ⟨_, hl.ready.back.const (f := tensorOp (onOp f x) u.val ()) ?_, funext (fun | () => rfl)⟩
  rw [tensorOp_hom]
  have hi := (ht.later he).tensor ku
  rw [add_neg_cancel] at hi
  exact trail_zero.mp hi

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
