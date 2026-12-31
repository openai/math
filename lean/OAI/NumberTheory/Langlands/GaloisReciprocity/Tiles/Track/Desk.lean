module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Prices
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mist

/-!
# Reels on one sheet: sizes and prices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Literal Logic.Langlands.Pulse Real


variable [Scope] [Clock] {M : Mission}

structure Desk (d : ℕ) (t : ∀ [Tick], Ticket) (shallow : Prop) (κ : HR)
    (k : ℝ) (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ)
    {S : ∀ [Tick], Sheet M} {A : ∀ [Tick], Alphabet}
    (a : ∀ [Tick], Setup S t.bonus.V A) : Prop where
  round : Round M d t shallow κ
  law : Law M d k
  paper : Paper k L P t.W t.prec S
  amp : Often (a.amp = t.amp)

namespace Desk

open Analysis.Langlands

variable {d : ℕ} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR} {k : ℝ} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {S : ∀ [Tick], Sheet M} {A : ∀ [Tick], Alphabet}
  {a : ∀ [Tick], Setup S t.bonus.V A}

variable (s : Desk d t shallow κ k L P a)
include s

def charge (_s : Desk d t shallow κ k L P a) :=
  (Nat.card (Axis M) : HR)^2 * fee k a (t.tab M d)

lemma kpos : 0 ≤ k := by linarith [s.law.two]

lemma gap : base.log ≺ₙ glim t.Δ :=
  (ltO_log large flush (between.trans credit)).trans s.round.log_fuel

lemma paid : 0 ≤ fee k a (t.tab M d) := by
  apply ink_nonneg
  pulse [s.round.tab] with h
  exact mul_nonneg (mul_nonneg (sq_nonneg _) s.kpos) h

lemma covers : fee k a (t.tab M d) ≤ s.charge := by
  apply le_mul_of_one_le_left s.paid
  apply one_le_pow₀
  exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := Axis M))

lemma pays {J : ∀ [Tick], ℝ} (h : Often (J ≤ t.tab M d)) :
    fee k a J ≤ s.charge := by
  refine le_trans ?_ s.covers
  apply ink_le
  pulse [h] with h
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg _) s.kpos)

lemma tracks : s.charge ≼ₙ ink (t.bill d) := by
  have e : fee k a (t.tab M d) = uf.std k * ink (t.amp^2 * t.tab M d) := by
    rw [← ink_std_mul]
    apply ink_congr
    pulse [s.amp] with e
    rw [e]; ring
  rw [charge,e]
  have : Limited (Nat.card (Axis M) : HR) := by
    convert limited_std (Nat.card (Axis M)) using 1; pulse; rfl
  exact (this.pow 2).mul_leO ((limited_std k).mul_leO s.round.charge)

lemma waived : Negligible κ s.charge := s.round.per_bill.mono s.tracks

lemma waived_fee : Negligible κ (fee k a (t.tab M d)) :=
  s.waived.mono (leO_of_le s.paid s.covers)

lemma size : Limited (glim (a.amp^2*(t.prec+1))) := by
  apply (limited_std 5).of_le
  · pulse [s.round.prec_huge.pos] with p; positivity
  · pulse [s.amp, limited_one.lt s.round.m_huge] with e p
    have := zero_lt_one.trans p
    rw [e, t.scale this, div_le_iff₀ this]
    unfold Ticket.prec; linarith

lemma bonus : Limited (glim a.prize) := by
  apply (limited_std 2).of_le
  · pulse; exact a.prize_nonneg
  · pulse [s.round.valid,s.amp,s.round.err] with v e p
    change a.amp^2 * log (Nat.card t.bonus.V) ≤ 2
    rw [e, t.scale v.box.pos, div_le_iff₀ v.box.pos]
    linarith [v.bonus.size]

lemma tune : Tune t.prec a where
  size := s.size.moderate
  prize := s.bonus.moderate
  amp := by
    pulse [s.amp] with e
    rw [e]; unfold Ticket.amp; positivity

lemma fine : Fine a.D κ s.charge where
  fee := s.waived
  size := by
    apply Limited.moderate; rw [limited_ink]
    apply (((limited_std ((M.r:ℝ)+1)).mul s.size).add s.bonus).of_le
    · pulse; exact a.D.f_nonneg
    · pulse [s.paper.valid]; exact a.f_le

lemma data : Outcomes d k L P t.W t.prec a :=
  s.law.outcomes s.paper s.tune

end Desk
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
