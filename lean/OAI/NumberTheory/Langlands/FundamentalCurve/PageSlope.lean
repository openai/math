module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.BoundedCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Approximating a finite-degree input from below -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

theorem Jet.lower_topOpt {R : Arith} [Coherent R] {C : R.Bundle}
    (hc : C.Neutral) {x} (hx : C.Rational x) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, let y := C.degree.topOpt ⊥ x v
      y ≤ x ∧ dist y x < ε ∧ Jet.SlopeLower C y (-v) := by
  obtain ⟨d,hd⟩ : ∃ d : ℝ, C.d x = d :=
    ⟨_, (EReal.coe_toReal (C.d_ne_top x) (Bundle.d_ne_bot.mpr hx)).symm⟩
  obtain ⟨v,hv⟩ := exists_gt (max 0 (-d / ε))
  rw [max_lt_iff, div_lt_iff₀ hε] at hv
  refine ⟨v, ?_⟩
  intro y
  obtain ⟨⟨_,hy⟩,ey⟩ := C.degree.topOpt_mem (bot_le (a := x)) v
  have h (z) (hz : z ≤ x) :
      C.d z + ↑(v * rk z) ≤ C.d y + ↑(v * rk y) :=
    (C.degree.reward_le_optVal ⟨bot_le,hz⟩ v).trans_eq ey.symm
  refine ⟨hy, ?_, fun z hz => Jet.shift0 (h z (hz.trans hy)) (by linarith)⟩
  have k := (h x le_rfl).trans (add_le_add (hc.nonpos y) le_rfl)
  rw [hd, ← EReal.coe_add, zero_add, EReal.coe_le_coe_iff] at k
  apply lt_of_mul_lt_mul_left _ hv.1.le
  rw [dist_eq_rdist, rdist_of_le hy]
  linarith

namespace Tower.Level.IsTape

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

theorem below [OptimizationAPI] {x : L.unary.pred X}
    (hx : (B.R.ofN X).Rational (L.D.sub.incl x)) :
    hl.ledger.BoundedBelowApprox x := by
  intro ε hε
  obtain ⟨v,hv⟩ := Jet.lower_topOpt X.property hx hε
  have p : L.sample.Problem (B.R.ofN X) ⊥ (L.D.sub.incl x) [] :=
    { lower := wire_core (⊥ : L.unary.pred X)
      upper := wire_core x
      le := bot_le
      finite := by simp
      uses := by simp [CutTilt.Uses] }
  have k := hl.source_good.optimizerLaws.core_topOpt p v
  rw [CutTilt.charges_nil, add_zero] at k
  exact ⟨⟨_,(L.mem_iff_core _).mpr k⟩, hv.1, hv.2.1, -v, hv.2.2⟩

end Tower.Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve
