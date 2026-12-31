module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Strings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomLink
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink.InkMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomFuzz
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Displacement under recoding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {p : Loom} {X Z : Reg R}

namespace Strings

open Optimization.Langlands

variable (q : Strings T p X Z)

def zip (v : p.Vec) := p.zip q.word q.pair v
def jump (v : p.Vec) (F : BS X) (G : BS Z) :=
  (F ⊗ₛ G).d ((F ⊗ₛ G).mv (q.zip v))

lemma pad_fixed (v : p.Vec) : (q.pad ⊗ₛ 0).mv (q.zip v) = q.pad ⊗ₛ 0 := by
  rw [pad,q.ink.scan_tensor_zero _ q.pair,zip,Loom.zip,q.ink.mv_scan]
  rfl

variable {v : p.Vec} (hv : p.Short v) (a : p.s.posn)

lemma jump_note (v : p.Vec) (G : BS Z) :
    q.jump v (q.note a) G ≤ q.jump v (q.tint a) G := by
  rw [jump,note]
  conv_lhs => rw [← add_zero G,add_tensor,mv_add,pad_fixed]
  exact d_add ..

include hv

lemma base_jump : q.jump v (q.note a) q.base ≤ 5/p.s.u^40000 := by
  apply (q.jump_note ..).trans
  apply (q.ink.move (q.word ⊗ₚ q.pair)
    ((p.fair_mask a).prod Fair.id) _ (p.ride v)).trans
  apply (add_le_add (p.fuzz_ride hv q.hw a)
    (mul_le_mul_of_nonneg_left (q.ink.err_tensor _ _ _ _ (p.fair_mask a) Fair.id)
      (by norm_num))).trans
  unfold tint
  linear_combination 2*(q.err_grid q.word (p.mask a)) + 2*q.err_pair


lemma zero_jump (hk : key v a = 1) : q.jump v (q.note a) 0 ≤ 5/p.s.u^40000 := by
  apply (q.jump_note ..).trans
  apply (q.ink.move (q.word ⊗ₚ q.pair)
    ((p.fair_mask a).comp Fair.fst) _ (p.ride v)).trans
  rw [tint,q.ink.scan_tensor_zero _ q.pair]
  apply (add_le_add (p.fuzz_ride_base hv q.hw a hk)
    (mul_le_mul_of_nonneg_left (q.err_grid _ _) (by norm_num))).trans
  have h : 0 ≤ 1/p.s.u^40000 := by have := p.pos; positivity
  linear_combination 2*h

omit hv

lemma normalized_jump (v : p.Vec) {F : BS X} {G : BS Z}
    (h : q.jump v F G ≤ 5/p.s.u^40000) :
    q.jump v (F.scale q.norm⁻¹) (G.scale q.norm⁻¹) ≤ Chime.slack p.P ^ 2 := by
  have hn := (inv_pos.mpr q.pos).le
  rw [jump,← tensor_scale,mv_scale,d_scale _ _ hn]
  apply (mul_le_mul_of_nonneg_left h hn).trans
  growth unfold [Chime.slack, Thermal.horizon] [p.huge,p.brick,q.norm_bounds]

lemma swap_jump (v w : p.Vec) (F : BS X) (G : BS Z) :
    ((F ⊗ₛ G).mv (q.zip v)).d ((F ⊗ₛ G).mv (q.zip w)) = q.jump (v-w) F G := by
  rw [← d_mv _ _ (q.zip w).symm, mv_symm, d_comm, ← mv_seq]
  unfold jump zip
  rw [p.zip_sub]

end Strings
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
