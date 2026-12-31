module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PortBeacon.Beacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.GridSpin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid.SquareGrid
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

public section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

theorem Grid.end_eq {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
    {p : WinRead S} {α β : Type} (t : LatExpr (Grid α β))
    (h : α → S.pred X) (v : β → S.pred X)
    (m s : ℝ) (g : p.Good (m*s)) :
    p.voids m (addMark t s) h v = p.voids m t h v := by
  have e : p.mark (m*s) X = ⊥ :=
    (eq_of_le_of_rk_ge bot_le (by rw [g.rk_mark]; simp)).symm
  simp only [WinRead.voids, addMark]
  change gap ⊤ (_ ⊔ p.mark _ _) / m = _
  rw [e, sup_bot_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal



namespace PortBeacon
open WireSys Grid WinRead
variable {S : WireSys B.R.N} (b : T.PortBeacon S)

structure Levelled : Prop where
  sm (j) : Smooth (b.read j)
  ct {X : B.R.N} (x : T.unary.pred X) : Continuous (fun z => T.D.action.act z x)
  sq (j) : SquareTest (b.read j)

theorem heatAt_pos (j z) : 0 < b.heatAt j z := mul_pos (b.pos j) (scale_pos z)

variable {α β : Type} {b}

theorem Levelled.regular
    (l : b.Levelled) (s : ℝ) (t : LatExpr (Grid α β))
    (h : α → S.pred X) (v : β → T.unary.pred X) :
    Continuous (fun z => b.forecast z s t h v) ∧
    ∀ z, Tendsto (b.flash z s t h v) b.ultra (𝓝 (b.forecast z s t h v)) := by
  let d (z : T.Z) := scale z * s
  let x (z : T.Z) (j : b.ι) := @paint _ X α β S.pred h (fun a => b.lift j z (v a))
  let a (z : T.Z) (u : ℝ) := scale z * u
  let r z j := spin (b.read j) (b.heat j) (d z) (Grid.trial X t) (x z j) (a z)
  let f z := limUnder (b.ultra : Filter _) (r z)
  have hf z : Tendsto (r z) b.ultra (𝓝 (f z)) := spin_limit _ l.sm b.pos ..
  have hd : Continuous d := continuous_scale.mul continuous_const
  have cf : Continuous f := by
    let bd w z := @paint _ X α β (fun _ => ℝ) (fun _ => 0)
      (fun a => dist (T.D.action.act w (v a)) (T.D.action.act z (v a)))
    refine spin_limit_continuous l.sm b.pos hd _ _ bd
      (fun _ => continuous_scale.mul continuous_const) ?_ ?_ hf
    · intro z Y i
      cases i with
      | row => exact tendsto_const_nhds
      | col a => exact tendsto_iff_dist_tendsto_zero.mp ((l.ct (v a)).tendsto z)
    · intro w z j Y i
      cases i with
      | row => exact (dist_self _).le
      | col =>
        simp only [x, paint, lift, RightAct.act_mul_app, Emb.dist_app]
        exact le_rfl
  have lim z : Tendsto (b.flash z s t h v) b.ultra
      (𝓝 ((max (d z) 0 * S.mass X - f z) / scale z)) := by
    refine ((tendsto_const_nhds.sub (hf z)).div_const _).congr fun j => ?_
    dsimp only [flash, heatAt]
    rw [mul_assoc, voids_spin _ _ _ (l.sm j) (b.pos j)]
  have eq z : b.forecast z s t h v = _ := (lim z).limUnder_eq
  simp_rw [eq]
  exact ⟨(((hd.max continuous_const).mul continuous_const).sub cf).div
    continuous_scale (fun z => (scale_pos _).ne'), lim⟩

variable (l : b.Levelled)
include l

theorem Levelled.tight {s : ℝ} (hs : 0 ≤ s) (z : T.Z)
    (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → T.unary.pred X) :
    Mesh.Tight s (S.mass X) (fun u => b.forecast z s (addMark t u) h v)
      (b.forecast z s (square t) (both h) (both v)) := by
  refine Mesh.Tight.limit (fun j => ?_) (fun u => (l.regular ..).2 z)
    ((l.regular ..).2 z)
  unfold flash
  have eq : (fun a => b.lift j z (both v a)) = both (fun a => b.lift j z (v a)) :=
    both_app (b.k.comp (T.D.action.act _)) v
  rw [eq]
  exact Grid.tight (l.sq j) (l.sm j).good hs (b.heatAt_pos j z) ..

theorem Levelled.nonneg (z : T.Z) (s : ℝ)
    (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → T.unary.pred X) :
    0 ≤ b.forecast z s t h v :=
  ge_of_tendsto' ((l.regular ..).2 _) fun _ =>
    div_nonneg (gap_nonneg ..) (b.heatAt_pos _ _).le

theorem Levelled.end_eq (z : T.Z) (s : ℝ)
    (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → T.unary.pred X) :
    b.forecast z s (addMark t s) h v = b.forecast z s t h v :=
  congrArg (limUnder _) (funext fun j => Grid.end_eq t _ _ _ _ ((l.sm j).good _))

end PortBeacon
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
