module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Twin
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBasic
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Reading off degree on intersections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

open Filter
open scoped Topology

section
variable {R : Arith} {X : R.C}

private def err (S U : Sb X) (w : ℝ) :=
  (R.capacity w (S ⊓ U).obj - R.chi w (S ⊓ U).obj) +
  (R.capacity w (S ⊔ U).obj - R.chi w (S ⊔ U).obj)

private theorem vanishes [R.Coherent] (S U : Sb X) :
    Tendsto (err S U) atTop (𝓝 0) := by
  unfold err
  simpa using (R.tendsto_capacity_sub_chi (S ⊓ U).obj).add
    (R.tendsto_capacity_sub_chi (S ⊔ U).obj)

end

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    (A : T.Atlas) [A.Valid] (e : T.Active y)
    [A.Unit] [e.Valid] [LookAPI] [ActiveTapeAPI]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]

variable {A e}

private theorem Perfect.error {v} {w : ℝ} {hw : 0 < w}
    {X : B.R.N} {S U : Sb (e.F.bundle X).obj} {p q}
    (hp : Perfect A e v hw S p) (hq : Perfect A e v hw U q) :
    |e.R.chi (w * scale v) (S ⊓ U).obj - scale v * rk (p ⊓ q)| ≤ err S U (w * scale v) := by
  rw [abs_le]
  unfold err

  have t := looks A e v hw
  constructor
  · linarith only [t.bound (hp.look.inf hq.look), e.R.chi_le_capacity (w*scale v) (S ⊔ U).obj]
  · have g := add_le_add hp.pays hq.pays
    rw [← mul_add, ← rk_sup_add_rk_inf,
      ← e.R.chi_sup_add_chi_inf] at g
    linarith only [g,t.bound (hp.look.sup hq.look),e.R.chi_le_capacity (w*scale v) (S ⊓ U).obj]
end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] (e : T.Active x) (r : T.Active y) (m : Move T x y)
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Unit] [e.Valid] [r.Valid] [LookAPI] [ActiveTapeAPI]

variable {A e r m}

theorem Twin.degree {S S' : Sb (e.F.bundle X).obj} {U U' : Sb (r.F.bundle X).obj}
    (h : Twin A e r m S U) (k : Twin A e r m S' U')
    (hr : r.R.rk (U ⊓ U').obj = e.R.rk (S ⊓ S').obj) :
    r.R.deg (U ⊓ U').obj = m.factor * e.R.deg (S ⊓ S').obj := by
  have hm : 0 < m.factor := scale_pos _
  have t : Tendsto (fun w => err U U' (w*m.factor)) atTop (𝓝 0) :=
    (vanishes U U').comp (tendsto_id.atTop_mul_const hm)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have b := t.add ((vanishes S S').const_mul m.factor)
  rw [mul_zero, add_zero] at b
  apply ge_of_tendsto b
  filter_upwards [eventually_gt_atTop 0] with w hw
  obtain ⟨p,a,b⟩ := h hw
  obtain ⟨q,c,d⟩ := k hw
  have u := b.error d
  rw [← m.emb.app_inf,m.emb.rk_app,chi,hr] at u
  have s := a.error c
  rw [scale_one,one_mul,mul_one,chi] at s
  have v := mul_le_mul_of_nonneg_left s hm.le
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm] at v
  unfold Move.factor at *
  rw [abs_le] at u v ⊢
  constructor
  · linarith only [u.1,v.2]
  · linarith only [u.2,v.1]
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
