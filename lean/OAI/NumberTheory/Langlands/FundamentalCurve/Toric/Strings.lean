module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomWord
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PingRate
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink.InkMove
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Flags for the loom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {p : Loom} {X Z : Reg R}

open Real

def Loom.pen (p : Loom) : Pen :=
  ⟨√p.s.u, 1/p.s.u^50000, Real.sqrt_pos.mpr p.pos, by have := p.pos; positivity⟩

structure Strings (T : Press R) (p : Loom) (X Z : Reg R) where
  word : Leaf T p.Word X
  pair : Leaf T p.Pair Z
  ink : Ink T
  good : ink.Good
  rate : ink.w = pingRate p.m

namespace Strings
attribute [instance] good

variable (q : Strings T p X Z)

def pad := q.ink.scan q.word Prod.snd p.pen
def tint (a : p.s.posn) := q.ink.scan q.word (p.mask a) p.pen
def note (a : p.s.posn) := q.tint a + q.pad

def base := q.ink.scan q.pair (fun z => z) p.pen
def norm := q.base.d 0

lemma clean_base : q.base.Clean := q.ink.clean_scan ..

lemma clean_note (a) : (q.note a).Clean :=
  (q.ink.clean_scan ..).add (q.ink.clean_scan ..)

lemma cap_note (a) : (q.note a).Capped (√p.s.u + √p.s.u) :=
  (q.ink.capped_scan ..).add (q.ink.capped_scan ..)

lemma hw : q.ink.w ∈ Set.Icc 0 1 := ⟨q.ink.pos.le,q.rate.trans_le (pingRate_one p.mh)⟩


variable {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
variable {Y : Reg R}

lemma err_pen (r : Leaf T A Y) (f : A → B) (h : volumeRate q.ink.w B ≤ √p.s.u) :
    q.ink.err r f (q.ink.scan r f p.pen) ≤ 1/p.s.u^40000 := by
  apply (q.ink.err_scan r f _ (a:=1) zero_lt_one (by rw [mul_one]; exact h)).trans
  dsimp only [Loom.pen]
  growth [p.huge]

lemma err_grid (r : Leaf T A Y) (f : A → p.Grid') :
    q.ink.err r f (q.ink.scan r f p.pen) ≤ 1/p.s.u^40000 := by
  apply q.err_pen
  exact (mul_le_of_le_one_left (Real.log_nonneg (one_le_size _)) q.hw.2).trans p.log_grid

lemma vol_pair : volumeRate q.ink.w p.Pair = 2/100 := by
  rw [q.rate]
  exact pingRate_twin p.mh

lemma err_pair : q.ink.err q.pair (fun z => z) q.base ≤ 1/p.s.u^40000 :=
  q.err_pen _ _ (by rw [vol_pair]; growth [p.huge])

lemma norm_bounds : 1/10 ≤ q.norm ∧ q.norm ≤ 1 := by
  have h := (q.ink.norm_err q.pair Fair.id q.base).trans q.err_pair
  rw [vol_pair,abs_le] at h
  have : 1/p.s.u^40000 ≤ 1/100 := by growth [p.huge]
  have lo : 12/100 ≤ √(2/100) := Real.le_sqrt_of_sq_le (by norm_num)
  have hi : √(2/100) ≤ 1/2 := (Real.sqrt_le_iff ..).mpr (by norm_num)
  unfold norm
  constructor <;> linarith

lemma pos : 0 < q.norm := (by norm_num : (0:ℝ) < 1/10).trans_le q.norm_bounds.1

end Strings
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
