module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Solo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mint
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.AimStep
import OAI.NumberTheory.Langlands.StrictTransport

/-!
# Transferring unary twice-square motions
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Analysis.Langlands

open ArithmeticIntersections ED Pairing Forms HeckeLFunctions Spool
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] [Division] [Algebra K0 B.k]
variable [Points B.k] [Points.FramesAPI B.k]
variable {L : T.Level} [L.CoreScores] [L.Running]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
variable {i : H →ₗᵢ[ℂ] L.height}
local notation "K" => (L.groundKit H)
open Align Align.Desk
open scoped CompactlySupported
local notation "Prof" => C_c(L.ground.Pt, ℝ)

variable {s : TopologicalSpace.Compacts L.ground.Pt} {D : SoloDesk L H}
variable {d : Type} [Fintype d] {A : Diagram d L.H.B}

def Plaque.solo (P : L.Plaque A) : Tube Unit d (hard L P.tag) :=
  ⟨P.C,P.p,fun _ => P.act,fun _ => P.g.lat⟩

lemma Solo.goal (hs : Solo D m s) (hi : Facing m i) (P : L.Plaque A)
    (hx : (hard L P.tag).Pos) {x v a}
    (ha : 0 ≤ a) (h : L.rowDefect A x (i v) ≤ a ^ 2) :
    D.Goal (m.marking ((K).ord 1)) P.solo (shapeStep x)
      (Tens.single 0 (2 • PSquare.mul ℝ v v)) (4*a*(a+‖v‖)) := by
  intro f φ hf
  have hφ (c) : (K).eval _ 1 (φ c) = f (P.act c) := by
    rw [← hs.pose]; exact hf.eval () c
  have k := hi.calibrated P.horizontal P.strict P.reads P.strictAct
    (hs.placed hx hf.placed) hφ x v
  apply Aim.one_leg (fun y => (K).mem_leg_unary _ _ _)
  exact le_of_sq_le_sq (le_of_eq_of_le k h) ha

open Arith
variable [Spot B.R] [L.WindowDepth]

lemma Solo.carry (hs : Solo D m s) (hi : Facing m i) (P : L.Plaque A)
    {x v} {p e e' : Prof} {b a ε : ℝ}
    (hq : L.UnarySlack s p e e')
    (hm : L.Move (A 0) (A (twice x)) p e b)
    (ha : 0 ≤ a) (hd : L.rowDefect A x (i v) ≤ a ^ 2)
    (he : b + 8*a*(a+‖v‖) < ε) :
    L.XApprox H m s (Tens.single 0 (2 • PSquare.mul ℝ v v)) p e' ε := by
  obtain ⟨hx,hn,u,hu⟩ := hs.motion (X := hard L P.tag) hq hm (P.strict 0) (P.strict _)
  have hw : P.solo.Works D.back L.hScalar :=
    ⟨hx, fun c => hs.back.const (f := P.act c) (P.strictAct c),
     fun _ => ⟨A,P.g,P.horizontal,P.strict.based,P.reads,rfl⟩⟩
  let δ := 4*a*(a+‖v‖)
  have hη : δ + δ < ε - b := by unfold δ; linarith
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have tr : D.Transfers (m.marking ((K).ord 1)) L.hScalar L.transverse := hs.transfers
  exact hs.issue hq.fits hq.fits_error'
    (tr (S := 0) (T := twice x) hw (hs.goal hi P hx ha hd)
      hn hn (by rw [shapeWidth_step, sub_zero]) hu _ hη)
    (show δ ≤ ε by linarith [hm.nonneg]) (by linarith)

public theorem unary_of_solo [L.Mint] (hi : Facing m i)
    (h : ∀ s : TopologicalSpace.Compacts L.ground.Pt, IsOpen (s : Set L.ground.Pt) →
      ∃ D, Solo D m s) :
    L.Unary H m i where
  plain {X s _ _ _ _ _} hq hm he := by
    obtain ⟨_,hs⟩ := h s hq.open_set
    obtain ⟨P,X,hP,j,hj⟩ := Mint.wire (L := L) X
    exact hs.loop (X := hard L X) hq (hm.wr hP) hj he.le
  square hq hh hm ha hd he := by
    obtain ⟨_,hs⟩ := h _ hq.open_set
    obtain ⟨P,hP,⟨p⟩,heq⟩ := Mint.mount hh
    exact hs.carry hi p hq (hm.wr hP) ha (by rw [heq]; exact hd) he

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
