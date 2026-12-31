module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Fee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.Mor.TorsionGap

/-!
# Repeating a fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Ladder

variable {R : Arith} {L : ℝ} {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L}
  {D : Ladder P s B}
variable {p : Nat.Primes} {u v w a b : ℝ}
variable {U V : ∀ w, (D.F w).Cut}

namespace Sound

variable (h : D.Sound)
include h

lemma pull_fixed (hp : p ∈ s) (le : u ≤ w) (e : D.Fixed U) :
    (D.rise p u w).pull (U w) = U u := by
  rw [← e hp le, (h.iso hp le).monic.pull_push]

lemma away {q} (hp : p ∈ s) (hq : q ∈ s) (ne : q ≠ p) (le : u ≤ w) (a b) :
    ((P.reduce p a b).map (D.step q u w)).IsIso :=
  ((h.captures hq le).sharp (h.generic hq le) (deep_nn _ _ le)).away
    (h.places.coprime hq hp ne) ..

lemma toll_repeat {t} (hp : p ∈ s) (uv : u ≤ v) (ut : u ≤ t)
    (diff : v-u = w-t) (e : D.Fixed U) (a b) :
    D.toll p u v a b (U v) = D.toll p t w a b (U w) := by
  obtain ⟨q,hq,ne⟩ := h.infinite.exists_notMem_finset ({p})
  have ne : q ≠ p := by simpa using ne
  have vw : v ≤ w := by linarith
  have := h.places.spec hp
  have mon := (h.away hp hq ne vw a b).monic
  have epic := (h.away hp hq ne ut a b).epic
  unfold toll PrimePlaces.sp
  rw [← e hq vw, ← (P.spec p).push_sp_monic _ _ _ _ mon,
    ← epic.range_seq ((P.reduce p a b).map (D.step p t w)), ← AF.map_seq,
    ← h.comm hp hq uv ut diff, AF.map_seq, Mor.range_seq, Mor.gapT, mon.pull_push]

lemma fee_repeat {t} (hp : p ∈ s) (uv : u ≤ v) (ut : u ≤ t)
    (diff : v-u = w-t) (e : D.Fixed U) :
    D.fee p u v (U v) = D.fee p t w (U w) := by
  rw [fee, fee, diff]
  exact h.toll_repeat hp uv ut diff e ..

lemma fee_scale (hp : p ∈ s) (le : u ≤ w) (e : D.Fixed U)
    (y : (D.F w).Visible (U w)) (n : ℕ) :
    D.fee p (w-n*(w-u)) w (U w) = n * D.fee p u w (U w) := by
  induction n with
  | zero =>
    have eq := h.fee_seq hp (le_refl w) le_rfl y
    rw [h.pull_fixed hp le_rfl e] at eq
    simp at eq ⊢
    exact eq
  | succ n ih =>
    rw [Nat.cast_succ]
    set r := w - (n+1 : ℝ)*(w-u)
    set t := w - (n:ℝ)*(w-u)
    have tw : t ≤ w := sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr le))
    have diff : t-r = w-u := by unfold t r; ring
    have rt : r ≤ t := by linarith
    rw [← h.fee_seq hp rt tw y, ih, h.pull_fixed hp tw e,
      h.fee_repeat hp rt (by linarith : r ≤ u) diff e]
    ring

end Sound

end Ladder

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
