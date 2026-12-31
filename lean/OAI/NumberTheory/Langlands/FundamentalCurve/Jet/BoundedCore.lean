module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree


/-!
# Slope-lower-bounded core cuts

Approximate every core cut by such cuts, using distance regularization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G]

variable {m : Sample P G}
variable {port : Port L}

variable {C : R.Bundle} {Y : C.Cut} {k w : ℝ}

/-- Rearrange shifts of extended-real inequalities. -/
theorem shift {a b : EReal} {u v u' v' : ℝ} (h : a + ↑u ≤ b + ↑v)
    (h' : u' - v' ≤ u - v) : a + ↑u' ≤ b + ↑v' := by
  calc a + ↑u'
    _ ≤ a + ↑(u + (v' - v)) :=
      add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith only [h']))
    _ ≤ b + ↑v' := by
      nth_rw 2 [show v' = v + (v'-v) by ring]
      rw [EReal.coe_add, EReal.coe_add, ← add_assoc, ← add_assoc]
      exact add_le_add h le_rfl

theorem shift0 {a b : EReal} {u v u' : ℝ} (h : a + ↑u ≤ b + ↑v)
    (h' : u' ≤ u - v) : a + ↑u' ≤ b := by
  simpa using shift h (u' := u') (v' := 0) (by simpa using h')

theorem shift' {a b : EReal} {u u' v' : ℝ} (h : a + ↑u ≤ b)
    (h' : u' - v' ≤ u) : a + ↑u' ≤ b + ↑v' :=
  shift (v := 0) (by simpa using h) (by simpa using h')

namespace SlopeLower

theorem rational (h : SlopeLower C Y k) : C.Rational Y := by
  have h₀ := h ⊥ bot_le
  rw [Bundle.d_bot, zero_add] at h₀
  exact Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le h₀).ne'

theorem clear (hc : C.Neutral) (hy : C.Clear Y) : SlopeLower C Y 0 :=
  fun Z _ => by simpa [(show C.d Y = 0 from hy)] using hc.nonpos Z

theorem mono (h : SlopeLower C Y k) {k' : ℝ} (hk : k' ≤ k) : SlopeLower C Y k' :=
  fun Z hz => (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (rk_mono hz))))).trans (h Z hz)

theorem capacity [Coherent R] (h : SlopeLower C Y k) (hw : 0 ≤ w + k) :
    C.degree.capacity Y w = (C.d Y).toReal + w * rk Y := by
  have hd := EReal.coe_toReal (C.d_ne_top Y) (Bundle.d_ne_bot.mpr h.rational)
  refine le_antisymm (C.degree.capacity_le fun x hx => ?_)
    (C.degree.le_capacity w le_rfl hd.le)
  rw [EReal.coe_add, hd, Degree.reward, Bundle.degree_apply]
  exact shift' (h x hx) (by
    linarith only [mul_nonneg hw (sub_nonneg.mpr (rk_mono hx))])

end SlopeLower

/-- Core cut bounded in slope below. -/
def Deep (m : Sample P G) (C : R.Bundle) (Y : C.Cut) : Prop :=
  m.Core C Y ∧ ∃ k, SlopeLower C Y k

namespace Deep

theorem code (h : Deep m C Y) : m.Code C Y := ⟨h.1, h.2.choose_spec.rational⟩

variable [Coherent R]

theorem optimum (hm : m.OptimizerLaws) (hy : m.Core C Y) {n : ℝ} (hn : 0 ≤ n) :
    ∃ X, m.Core C X ∧ ∀ Z, C.d Z + ↑(n * (dist Y X - dist Y Z)) ≤ C.d X := by
  let J : CutTilt C.Cut := [(⟨2*n, by positivity⟩, Y)]
  let D := C.degree + J.charges
  obtain ⟨X,hx,-,hr⟩ := hm.optimum hy.neutral J (by simp [J, hy]) n
  refine ⟨X,hx,fun Z => ?_⟩
  have h : D.reward n Z ≤ D.reward n X :=
    (D.reward_le_optVal ⟨bot_le, le_top⟩ _).trans hr.ge
  simp only [D, J, Degree.reward, Degree.add_apply, CutTilt.charges_apply,
    CutTilt.charge_cons, CutTilt.charge_nil, add_zero, Bundle.degree_apply, add_assoc,
    ← EReal.coe_add] at h
  change C.d Z + ↑(-(2*n*gap Z Y) + n*rk Z) ≤ C.d X + ↑(-(2*n*gap X Y) + n*rk X) at h
  apply shift0 h
  simp only [dist_eq_rdist, rdist, gap, inf_comm Y]
  exact le_of_eq (by ring)

theorem dense (hm : m.OptimizerLaws) (hy : m.Core C Y) :
    Y ∈ closure {X | Deep m C X ∧ C.d Y ≤ C.d X} := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨W,hw,hw'⟩ := Metric.mem_closure_iff.mp hy.visible ε hε
  obtain ⟨n,hn⟩ := exists_gt (max 0 (-(C.d W).toReal / (ε - dist Y W)))
  rw [max_lt_iff, div_lt_iff₀ (by exact sub_pos.mpr hw')] at hn
  obtain ⟨X,hx,h⟩ := optimum hm hy hn.1.le
  refine ⟨X,⟨⟨hx,-n,?_⟩,?_⟩,?_⟩
  · intro Z hz
    refine le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)) (h Z)
    rw [← rdist_of_le hz, ← dist_eq_rdist, dist_comm Z, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [dist_triangle Y X Z]) hn.1.le
  · refine le_trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr ?_)) (h Y)
    simpa using mul_nonneg hn.1.le (dist_nonneg (x := Y) (y := X))
  · have hh := (h W).trans (hy.neutral.nonpos _)
    rw [← EReal.coe_toReal (C.d_ne_top W) (Bundle.d_ne_bot.mpr hw), ← EReal.coe_add,
      EReal.coe_nonpos] at hh
    apply lt_of_mul_lt_mul_left _ hn.1.le
    linarith only [hn.2, hh]

end Deep
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
