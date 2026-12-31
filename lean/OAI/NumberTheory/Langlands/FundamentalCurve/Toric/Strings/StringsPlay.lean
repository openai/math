module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Strings.StringsInstrument
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomFuzz

/-!
# Repeated targets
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

lemma wraps {v : p.Vec} (hv : p.Short v) :
    Dial.Wraps p.turn (p.ride v) (p.target v) q.ink.w p.s.u := by
  intro a
  refine ⟨p.alter v a, fun y => p.turn a y / y.2, Prod.snd, p.fair_alter ..,
    fun _ => p.residual a, (p.fuzz_alter hv q.hw a).trans ?_⟩
  exact one_div_le_one_div_of_le (pow_pos p.pos _) (pow_le_pow_right₀ p.one_le (by decide))

lemma witness {v : p.Vec} (hv : p.Short v) (h : d.Calm x q.ink p.s.u) :
    (q.instrument d x).shift.Witness (q.zip v)
      (fun a => (q.instrument d x).reading (key v a)) (8/p.s.u^3) :=
  d.witness q.word q.pair x p.turn (p.ride v) (p.target v) (q.wraps hv) p.one_le h

variable {H : Axes R} {l : Lens}

lemma plays (ready : d.Ready x q.pair q.word p.digit H q.ink l)
    {ε : ℝ} (hε : 4/p.s.u ≤ ε) (hl : l.n ≤ p.s.u) :
    (q.instrument d x).Plays H l ε where
  size := p.size
  good := q.chime_good
  time := q.time
  drum := q.drum d x ready
  sensor := ready.short
  pos := q.amp_pos
  lo := rfl
  fixes i a := q.still_here d a (p.turn i)
  targets i k h := by
    refine ⟨_,p.diff_signed h, fun n hn => ?_⟩
    have le := (Nat.cast_le (α:=ℝ)).mpr hn |>.trans hl
    refine ⟨_,q.tolerates hε le,?_⟩
    simpa only [key_nsmul,← q.delta_reps] using!
      q.witness d x (p.short_mult (p.diff_signed h) le) ready.calm
end Strings
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
