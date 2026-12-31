module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.Mor.TorsionGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Output toll

Fee is the gap of the specialized *output* cut against the image of the step,
on a window deep enough to see all the loss. Using this cokernel-style
definition lets us readily bound differences of crossing lengths too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Ladder

variable {R : Arith} {L : ℝ} {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L}
  {D : Ladder P s B}
variable (D)

def toll (p : Nat.Primes) (u w a b : ℝ) (Y : (D.F w).Cut) : ℝ :=
  gap (P.sp p a b (D.F w) Y) ((P.reduce p a b).map (D.step p u w)).range

def fee (p : Nat.Primes) (u w : ℝ) : (D.F w).Cut → ℝ :=
  D.toll p u w 0 (B.upperDepth p (w-u))

end Ladder

section

variable {R : Arith} {A B : R.Bundle} {v : R.Place} {d a b : ℝ}
variable {f : Mor A.obj B.obj}

private lemma coloss (hf : (R.η.map f).IsIso) (cap : v.CapturesLoss f d)
    (hd : 0 ≤ d) (deep : d ≤ b - a) :
    gap ⊤ ((v.reduce a b).map f).range = B.deg - A.deg := by
  change _ = R.deg B.obj - R.deg A.obj
  rw [gap_eq, top_sup_eq, rk_sb_top, rk_sb, ← Mor.push_top,
    R.deg_push, top_inf_eq, R.deg_top, ← cap.eq hf hd deep]
  rw [v.deg_reduce, v.deg_reduce, Place.rk_isogeny hf, sub_sub_cancel]
  rfl

lemma receipt (hf : (R.η.map f).IsIso) (cap : v.CapturesLoss f d)
    (s : Specialization v) [s.Good] (hd : 0 ≤ d) (deep : d ≤ b - a)
    {Y : B.Cut} (y : B.Rational Y) :
    gap (s.sp a b B Y) ((v.reduce a b).map f).range =
      B.rd Y - A.rd ((A.map B f).pull Y) := by
  have x := y.pull A f
  have t := x.tailLE_quot y v hf rfl
  have q := coloss t.left (t.capturesLoss cap hd) hd deep
  let F := v.reduce a b
  have e := y.reduce_short v a b
  have ker : (F.map y.quotProj).ker = s.sp a b B Y := by
    rw [← e.exact.range, s.sp_of_sat a b y]
    rfl
  have im : (F.map (x.quotLift y f)).range =
      (F.map y.quotProj).push (F.map f).range := by
    rw [← Mor.range_seq, ← F.map_seq, ← x.proj_quotLift y le_rfl,
      F.map_seq, (x.reduce_short v a b).epic.range_seq]
  rw [im, ← e.epic.range, ← Mor.push_top (F.map y.quotProj), Mor.gapT,
    Mor.pull_push, ker, sup_comm, x.deg_quot, y.deg_quot] at q
  have p := coloss hf cap hd deep
  rw [gap_eq, top_sup_eq] at p q
  rw [gap_eq, Bundle.rd, Bundle.rd]
  linarith only [p, q]

end

namespace Ladder

variable {R : Arith} {L : ℝ} {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L}
  {D : Ladder P s B}
variable {p : Nat.Primes} {u v w a b : ℝ}
variable {U V : ∀ w, (D.F w).Cut}

namespace Sound

variable (h : D.Sound)
include h

omit h in
lemma deep_nn (B : Box L) (p : Nat.Primes) (le : u ≤ w) :
    0 ≤ B.upperDepth p (w-u) :=
  mul_nonneg (add_nonneg (sub_nonneg.mpr le) (mul_nonneg B.pos.le (logPrime_pos p).le))
    B.band.upper_pos.le

lemma generic (hp : p ∈ s) (le : u ≤ w) : (R.η.map (D.step p u w)).IsIso :=
  (Bundle.map_genIso_iff ..).mp (h.iso hp le)

lemma continuous_toll (hp : p ∈ s) (u w a b) : Continuous (D.toll p u w a b) := by
  have := h.places.spec hp
  exact continuous_gap.comp (((P.spec p).continuous_sp _ _ _).prodMk continuous_const)

lemma continuous_fee (hp : p ∈ s) (u w) : Continuous (D.fee p u w) :=
  h.continuous_toll hp ..

variable {Y : (D.F w).Cut}

lemma toll_receipt (hp : p ∈ s) (le : u ≤ w)
    (deep : B.upperDepth p (w-u) ≤ b-a) (y : (D.F w).Rational Y) :
    D.toll p u w a b Y = (D.F w).rd Y - (D.F u).rd ((D.rise p u w).pull Y) := by
  have := h.places.spec hp
  exact receipt (h.generic hp le) (h.captures hp le) _ (deep_nn _ _ le) deep y

lemma fee_receipt (hp : p ∈ s) (le : u ≤ w) (y : (D.F w).Rational Y) :
    D.fee p u w Y = (D.F w).rd Y - (D.F u).rd ((D.rise p u w).pull Y) :=
  h.toll_receipt hp le (by simp) y

lemma toll_deep (hp : p ∈ s) (le : u ≤ w)
    (deep : B.upperDepth p (w-u) ≤ b-a) (y : (D.F w).Visible Y) :
    D.toll p u w a b Y = D.fee p u w Y := by
  refine y.induction (P := fun Y => D.toll p u w a b Y = D.fee p u w Y) ?_ ?_
  · exact isClosed_eq (h.continuous_toll hp ..) (h.continuous_fee hp ..)
  · intro X x
    rw [h.toll_receipt hp le deep x, h.fee_receipt hp le x]

lemma fee_seq (hp : p ∈ s) (uv : u ≤ v) (vw : v ≤ w) (y : (D.F w).Visible Y) :
    D.fee p u v ((D.rise p v w).pull Y) + D.fee p v w Y = D.fee p u w Y := by
  refine y.induction (P := fun Y =>
    D.fee p u v ((D.rise p v w).pull Y) + D.fee p v w Y = D.fee p u w Y) ?_ ?_
  · exact isClosed_eq (((h.continuous_fee hp u v).comp
      (D.rise p v w).continuous_pull).add (h.continuous_fee hp v w)) (h.continuous_fee hp ..)
  · intro X x
    rw [h.fee_receipt hp uv (x.pull ..), h.fee_receipt hp vw x,
      h.fee_receipt hp (uv.trans vw) x, ← Mor.seq_pull, Bundle.map_seq_map,
      h.seq hp uv vw]
    abel

lemma fee_bot (hp : p ∈ s) (u w) : D.fee p u w ⊥ = 0 := by
  have := h.places.spec hp
  unfold fee toll PrimePlaces.sp
  rw [Specialization.sp_bot, gap_eq_zero]
  exact bot_le

end Sound

end Ladder

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
