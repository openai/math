module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Beacon

/-!
# Descending muted peaks through a quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Set Filter TimeGroup Topology
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {C : B.R.N}
variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {H : Type} [Group H] [TopologicalSpace H]
variable (q : G →ₜ* H)

variable {q} {p : Dial B D C}


variable (hp : Muted q p)
include hp

open Dial

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem Muted.move {z z' : TimeGroup G} (e : map q z = map q z') :
    turn D C z p.Y = turn D C z' p.Y := by
  have h : map q (z*z'⁻¹) = 1 := by rw [map_mul,e,map_inv,mul_inv_cancel]
  let k := z.2*z'.2⁻¹
  have t : z*z'⁻¹ = kLift k := by
    have hx := congrArg Prod.fst h
    exact Prod.ext hx rfl
  have m := hp.2 k (congrArg Prod.snd h)
  calc
    _ = turn D C ((z*z'⁻¹)*z') p.Y := by rw [inv_mul_cancel_right]
    _ = _ := by rw [t,turn_mul,m]

variable [TangentAPI] [GermSpecAPI]

theorem Muted.curve (v : Sight B.P D) (x u : Multiplicative ℝ)
    {z z' : TimeGroup G} (e : map q z = map q z') {d : ℝ} (hd : 0 < d)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    v.curves d z (p.seed x u).expr [] r = v.curves d z' (p.seed x u).expr [] r := by
  have h : v.drive z (p.seed x u) = v.drive z' (p.seed x u) := by
    funext n
    dsimp only [Sight.drive, seed]
    rw [← turn_mul, ← turn_mul]
    exact hp.move (by simp only [map_mul,e])
  rw [v.probe_curve _ _ hd hr, v.probe_curve _ _ hd hr, Sight.echoLen, Sight.echoLen, h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
