module

public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd

/-!
# Orbit cuts; cheap approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

variable {R₀ : Arith} [R₀.NeutralTensor]

section
variable {H : Type} [Group H]

/-- Membership phrased on bundle cuts. -/
def Member (d : R₀.wires.SubRightAct H) (A : R₀.N)
    (Y : (R₀.ofN A).Cut) : Prop :=
  d.sub.mem (X := A) Y

/-- Action retyped on bundle cuts. -/
def turn (d : R₀.wires.SubRightAct H) (A : R₀.N)
    (z : H) (Y : (R₀.ofN A).Cut) : (R₀.ofN A).Cut :=
  d.eval (X := A) z Y

variable {d : R₀.wires.SubRightAct H} {A : R₀.N} {Y Y' : (R₀.ofN A).Cut}

theorem Member.one (h : Member d A Y) : turn d A 1 Y = Y :=
  d.eval_one (X := A) h

theorem turn_mul (d : R₀.wires.SubRightAct H) (A : R₀.N)
    (z z' : H) (Y : (R₀.ofN A).Cut) :
    turn d A (z * z') Y = turn d A z' (turn d A z Y) :=
  d.eval_mul (X := A) ..

theorem Member.move (_h : Member d A Y) (z : H) : Member d A (turn d A z Y) :=
  d.eval_mem (X := A) ..

theorem Member.dist_eq (h : Member d A Y) (h' : Member d A Y') (z : H) :
    dist (turn d A z Y) (turn d A z Y') = dist Y Y' := by
  change dist (d.eval (X := A) z Y) (d.eval (X := A) z Y') = _
  erw [d.eval_of_mem _ h, d.eval_of_mem _ h', Emb.dist_app, Emb.dist_app]
  rfl

theorem Member.inv_dist (h : Member d A Y) (z z' w : H) :
    dist (turn d A (z * w) Y) (turn d A (z' * w) Y) =
      dist (turn d A z Y) (turn d A z' Y) := by
  rw [turn_mul, turn_mul]
  exact (h.move z).dist_eq (h.move z') w

theorem continuous_turn [TopologicalSpace H] (hc : d.IsContinuous) :
    Continuous (fun z => turn d A z Y) :=
  hc.eval (X := A) _

end
variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {A : B.R.N} {Y : (B.R.ofN A).Cut}

theorem Member.code (h : Member D A Y) (hd : IsCover B D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ X : (B.R.ofN A).Cut, Member D A X ∧ (B.R.ofN A).Rational X ∧ dist Y X < ε := by
  let U : D.sub.sys.pred A := ⟨Y, h⟩
  obtain ⟨X, hX, hdist⟩ := Metric.mem_closure_iff.mp (hd.dense A U) ε he
  exact ⟨X.1, X.2, Bundle.d_ne_bot.mp hX, hdist⟩

theorem Member.finite (h : Member D A Y) (hd : IsCover B D)
    (hy : (B.R.ofN A).Rational Y) (z : TimeGroup G) :
    (B.R.ofN A).d (turn D A z Y) = ((scale z * (B.R.ofN A).rd Y : ℝ) : EReal) := by
  rw [EReal.coe_mul, hy.coe_rd]
  exact hd.scales z (X := A) h

theorem Member.rat (h : Member D A Y) (hd : IsCover B D)
    (hy : (B.R.ofN A).Rational Y) (z : TimeGroup G) :
    (B.R.ofN A).Rational (turn D A z Y) :=
  Bundle.d_ne_bot.mp ((h.finite hd hy z).trans_ne (EReal.coe_ne_bot _))

theorem Member.rd (h : Member D A Y) (hd : IsCover B D)
    (hy : (B.R.ofN A).Rational Y) (z : TimeGroup G) :
    (B.R.ofN A).rd (turn D A z Y) = scale z * (B.R.ofN A).rd Y := by
  unfold Bundle.rd
  rw [h.finite hd hy z, EReal.toReal_coe]
  rfl

theorem Member.cheap (h : Member D A Y) (hd : IsCover B D)
    (z : ℝ → TimeGroup G) (hz : Tendsto (fun n => scale (z n)) atTop (𝓝 0)) :
    (B.R.ofN A).Cheap (fun n => turn D A (z n) Y) := by
  intro ε he
  obtain ⟨X,hx,rx,dist⟩ := h.code hd he
  have hm := hz.mul_const ((B.R.ofN A).rd X)
  rw [zero_mul] at hm
  filter_upwards [hm.eventually_const_le (sub_lt_self _ he)] with n hn
  refine ⟨turn D A (z n) X, ?_, ?_⟩
  · exact ((h.dist_eq hx (z n)).trans_lt dist).le
  · rw [hx.finite hd rx]
    exact EReal.coe_le_coe_iff.mpr hn

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
