module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Strings.StringsMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomLabel
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Capped.CapSq
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# The loom chime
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

def here (a : p.s.posn) := (q.note (sameRow.rep a)).scale q.norm⁻¹
def amp := 2 * p.s.u^10 * q.norm

lemma amp_pos : 0 < q.amp := by growth unfold [amp] [q.pos,p.pos]
lemma inv_pos : 0 < q.norm⁻¹ := _root_.inv_pos.mpr q.pos

lemma clean_here (a) : (q.here a).Clean := (q.clean_note _).scale q.inv_pos.le

lemma capped_here (a) : (q.here a).Capped (p.P/4) := by
  apply ((q.cap_note _).scale q.inv_pos.le).mono
  growth [q.norm_bounds,p.huge,p.brick]

def cell : Cell (ι := p.s.posn) sameRow X where
  x := {
    atI := q.here
    free a := (q.clean_here a).free
    simple a := (q.clean_here a).simple
    respects _ _ h := by rw [here,here,h.rep_eq] }
  lo := q.amp⁻¹
  hi := p.P/4

lemma legal : q.cell.Legal :=
  ⟨⟨by change 0 ≤ (p.P:ℝ)/4; positivity, q.capped_here,fun a => (q.clean_here a).mean⟩,
    _root_.inv_pos.mpr q.amp_pos, by
      change q.amp⁻¹ ≤ p.P/4
      growth unfold [amp] [p.huge,p.brick,q.norm_bounds]⟩

@[implicit_reducible]
def chime : Chime (ι := p.s.posn) R sameRow p.N where
  a := X
  cell := q.cell
  z := Z
  probe := q.base.scale q.norm⁻¹
  go i := q.zip (p.vec i)

lemma clean_probe : q.chime.probe.Clean := q.clean_base.scale q.inv_pos.le


lemma time : q.chime.time = 1 := by
  change (q.base.scale q.norm⁻¹).sq = 1
  rw [sq_scale _ q.inv_pos.le,← d_zero_sq,← mul_pow]
  rw [show q.base.d 0 = q.norm from rfl, inv_mul_cancel₀ q.pos.ne', one_pow]

lemma chime_good : q.chime.Good p.P p.rep where
  legal := q.legal
  root := ⟨q.clean_probe.free,q.clean_probe.simple⟩
  mean := q.clean_probe.mean
  bound a := by rw [time,mul_one]; exact (q.capped_here a).sq_le
  swap j k := p.swap _ _ (p.vec j) (p.vec k)
  quiet a j := by
    rw [time,mul_one]
    apply pow_le_pow_left₀ (d_nonneg ..)
    dsimp only [Shot.view,Chime.root]
    rw [mv_refl]
    exact q.normalized_jump _ (q.base_jump (p.short_vec j) (sameRow.rep a))
  cover a j := by
    rw [time,mul_one]
    apply pow_le_pow_left₀ (d_nonneg ..)
    have h := q.normalized_jump _ (q.zero_jump (p.short_diff (p.rep a j) j)
      (sameRow.rep a) (p.key_rep ..))
    rw [zero_scale,← swap_jump] at h
    exact h

lemma delta_reps (i j : p.Index) (n : ℕ) :
    (q.chime.delta i j).reps n = q.zip (n • (p.vec i - p.vec j)) := by
  rw [zip,p.zip_reps,p.zip_sub]
  rfl


def loud (a : p.s.posn) := (q.here a).scale q.amp

lemma loud_eq (a) : q.loud a = (q.note (sameRow.rep a)).scale (2 * p.s.u^10) := by
  rw [loud,here,scale_scale _ q.inv_pos.le q.amp_pos.le,amp,
    mul_inv_cancel_right₀ q.pos.ne']

lemma clean_loud (a) : (q.loud a).Clean := (q.clean_here a).scale q.amp_pos.le

lemma amp_nn (p : Loom) : 0 ≤ 2 * p.s.u^10 := by have := p.pos; positivity

lemma capped_loud (a) : (q.loud a).Capped (p.s.u^11) := by
  rw [loud_eq]
  apply ((q.cap_note _).scale (amp_nn p)).mono
  growth [p.huge]

lemma tolerates {ε : ℝ} (hε : 4/p.s.u ≤ ε) {n : ℕ} (hn : n ≤ p.s.u) :
    1 / p.s.u + (n * (p.s.massInv*q.amp / (p.P:ℝ)^4) + 8/p.s.u^3) ≤ ε := by
  growth unfold [Spin.massInv,amp] [q.norm_bounds,p.huge,p.brick,hn,hε]

end Strings
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
