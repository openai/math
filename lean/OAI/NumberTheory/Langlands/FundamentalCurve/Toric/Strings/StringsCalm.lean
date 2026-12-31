module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Strings.StringsChime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Waver
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Displacement under dial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {p : Loom} {X Z : Reg R}

namespace Strings
variable (q : Strings T p X Z)
variable {U : Type} {W : Reg R} (d : Dial T p.Grid' U W) (x : W.Cut)

lemma still_pad : d.Still q.word q.pad := d.still_scan _ q.ink _ _
lemma still_tint (a : p.s.posn) : d.Still q.word (q.tint a) := d.still_scan _ q.ink _ _

lemma still_here (a : p.s.posn) : d.Still q.word (q.here a) :=
  ((q.still_tint d _).add (q.still_pad d)).scale _

lemma still_loud (a : p.s.posn) : d.Still q.word (q.loud a) :=
  (q.still_here d a).scale _

variable (h : d.Calm x q.ink p.s.u)
include h

lemma soft (a : p.s.posn) :
    d.waver q.word ((ind x).scale (1/p.s.u^4))
      (q.note (sameRow.rep a)) (p.turn a⁻¹) ≤ 2/p.s.u^7 := by
  have small : 1/p.s.u^40000 ≤ 1/p.s.u^10 := by growth [p.huge]
  obtain ⟨v,w,e⟩ := p.factors a
  rw [e, show (2:ℝ)=1+1 by norm_num, add_div, note]
  apply (d.waver_mul ..).trans
  apply add_le_add
  · rw [add_comm (q.tint _)]
    apply (d.waver_add _ _ _ _ _ (q.still_tint d _)).trans
    exact h _ Fair.snd v _ ((q.err_grid ..).trans small)
  · apply (d.waver_add _ _ _ _ _ (q.still_pad d)).trans
    exact h _ (p.fair_mask _) w _ ((q.err_grid ..).trans small)


lemma soft_loud (a : p.s.posn) :
    d.waver q.word ((ind x).scale (2*p.s.T))
      (q.loud a) (p.turn a⁻¹) ≤ p.s.u^4 := by
  have hu := p.pos
  rw [loud_eq,
    show 2*p.s.T = 2*p.s.u^10 * (1/p.s.u^4) by unfold Spin.T; field_simp,
    ← scale_scale _ (by positivity) (amp_nn p), d.waver_scale _ _ _ _ (amp_nn p)]
  apply (mul_le_mul_of_nonneg_left (q.soft d x h a) (amp_nn p)).trans
  growth [p.huge]

end Strings
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
