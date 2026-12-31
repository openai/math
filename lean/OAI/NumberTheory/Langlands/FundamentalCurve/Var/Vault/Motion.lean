module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Sale
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Pulses and motions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}

namespace Vault

variable (Q : Vault D L)
variable {m n d : Machine L.P} {A B : Shape}
variable {E : Clear U R}

def turn (w : TimeGroup G) : M.Sq Unit := Real.sqrt w.scale • M.twin (Q.π w)

theorem turn_mul (w : TimeGroup G) :
    Q.turn w * (Q.turn w)ᴴ = w.scale • (1 : M.Sq Unit) := by
  rw [turn, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    ← M.twin_star, ← M.twin_mul, Q.unitary, M.twin_one, smul_smul,
    Real.mul_self_sqrt w.scale_pos.le]

theorem turn_right {ι} (w : TimeGroup G) (x : M.Rect ι Unit) (i j) :
    (x * Q.turn w) i j = Real.sqrt w.scale • (x i j * Q.π w) := by
  cases j
  simp [turn, mul_apply]

theorem cost_turn (f : A.pos ↪ m.A.pos) (w : TimeGroup G) (x : M.Rect A.pos Unit) :
    L.cost m (x * Q.turn w) f = w.scale * L.cost m x f := by
  simp only [Arc.cost, ModeAlg.var, ModeAlg.rent, ModeAlg.sandwich_apply,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [M.tr_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Q.turn_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, map_smul,
    smul_eq_mul, mul_left_comm]

structure Spin (p q : Q.H.Pulse A) (z : I → TimeGroup G) (w : TimeGroup G) : Prop where
  col : Q.H.column q = Q.H.column p * Q.turn w
  live : Q.H.live q = Q.H.live p
  fold (m : Machine L.P) (f) :
    Fold ((Q.radiate m p f).move z) (Q.radiate m q f) (.refl _)

theorem spin (p : Q.H.Pulse A) {z : I → TimeGroup G} {w}
    (hz : Tendsto z U.f (𝓝 w)) : ∃ q, Q.Spin p q z w := by
  obtain ⟨q,hl,hc,hd,he⟩ := Q.sound.motion p z w hz
  have hc' : Q.H.column q = Q.H.column p * Q.turn w :=
    hc.trans (Matrix.ext fun i j => (Q.turn_right ..).symm)
  refine ⟨q,hc',hl,fun m f => Fold.congr ?_ ?_⟩
  · have lim := (((TimeGroup.continuous_scale.tendsto w).comp hz).const_sub w.scale).mul_const
      (L.cost m (Q.H.column p) f)
    rw [sub_self, zero_mul] at lim
    refine lim.congr' ?_
    filter_upwards [hd] with i hi
    simp only [Nozzle.move, radiate, hc', hi, Q.cost_turn, Function.comp_apply]
    ring
  · filter_upwards [he m f] with i hi
    exact congrArg D.sub.incl.app hi.symm

variable {Q} in
theorem Spin.bid [OnClock D] [NozzleAPI] [U.CI] {p q : Q.H.Pulse A} {w}
    (h : Q.Spin p q (fun _ => w) w) (hm : L.Green m) (f : A.pos ↪ m.A.pos) (t : ℝ)
    (J : CutTilt (Sb (m.amb ⊗ₒ E))) :
    Q.voice.bid m q f (w.scale * t) (J.rescale (ratio w)) =
      w.scale * Q.voice.bid m p f t J := by
  have he : Fold ((Q.broadcast m E p f).move (fun _ => w))
      (Q.broadcast m E q f) (.refl _) := by
    have g := (h.fold m f).tensor (.refl (.idle D E))
    rw [broadcast, tensor_move, idle_move]
    rw [IsoA.tensor_refl] at g
    exact g
  have hc := he.buy_eq ((Q.broadcast_soft p f hm E).move tendsto_const_nhds)
    (w.scale * t) ((J.refMap (Q.board m E).pull).rescale (ratio w))
  rw [IsoA.refl_hom, show (aid _).push = id from funext Mor.aid_push, CutTilt.refMap_id,
    buy_move (Q.broadcast_soft p f hm E)] at hc
  simp only [voice]
  rw [CutTilt.refMap_rescale, hc, mul_div_assoc]

end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
