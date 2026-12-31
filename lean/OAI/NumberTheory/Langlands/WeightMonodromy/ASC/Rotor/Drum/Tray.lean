module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Ticket
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Hoop
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Shelf
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Dawn
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Phi
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Bridle
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Bell
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Dissolve

/-! A tray of slots ready for the drum. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
    {v : R.Place} {s : Specialization v} {p : Nat.Primes}

/-- Drum slots taken from a shelf. -/
def Tray (d : Drum R K) (p : Nat.Primes) (s : Specialization v) : Prop :=
  ∃ P, Shelf p s d.bundle d.w P ∧ P K = d.slot

omit [Ambient R] in
theorem short (d : Drum R K) : d.I.len ≤ Real.log 2 :=
  d.I.len_le.trans (by linarith [Real.log_two_gt_d9])

variable {d : Drum R K} (ht : d.Tray p s)

include ht

theorem Tray.hoop (M : Mount S R) (A) : d.Hoop s v.len M A := by
  obtain ⟨P, sh, eqn⟩ := ht
  obtain ⟨a, H⟩ := sh.lossFrame (M.r.neutral A) (M.r.row A).dim_pos d.fits
  refine ⟨a, ?_⟩
  rw [← eqn]
  exact H .total

private theorem Tray.stamp : ∃ k, StampLoss s v.len d.bundle 1 d.w d.slot d.I k := by
  obtain ⟨P, sh, eqn⟩ := ht
  obtain ⟨_, l, σ⟩ := sh.loss K
  rw [← eqn]
  exact ⟨_, StampLoss.total l σ (d.short.trans (log_two_le_logPrime _))⟩

variable [KernelDiffAPI] [R.Excess] [s.Good] (h : M.Valid)

theorem Tray.calm {m} (margin : Margin ⊥ K p m) (hm : 0 ≤ m) :
    ∃ c, d.Calm h (s.lossAt v.len) c (sunrise m) := by
  obtain ⟨k, stamp⟩ := ht.stamp
  have scalar := dye_scalar stamp
  refine ⟨_, scalar, fun A => dye_melt stamp h (ht.hoop M A), ?_, ?_⟩
  · intro A B f x _
    obtain ⟨_, sh, _⟩ := ht
    rw [leak, leak, show d.strands h (fun g => S.run f (x g)) =
      fun g => M.r.weave d.bundle f (d.strands h x g) from funext (d.strands_port _ _ _)]
    exact weave_lossAt _ d.row (sh.reads .total) sh.neutral _ _
  intro A x hx law i
  obtain ⟨_, sh, eqn⟩ := ht
  have dial : Winding.Dial (M.r.tile A) (fun _ => d.w) (fun g => (send h (x g)).toScore) :=
    ⟨fun _ => clear_send h _, hx.send h⟩
  have price := sh.phi (M.r.neutral A) (M.r.dim A) d.short d.pos
    (mul_lt_of_lt_one_left d.pos d.len) margin dial (fun g => (law_send h _).trans (law _ i))
  have cell : scalarLoss s d.bundle d.slot d.I (fun _ => d.w) / d.w^2 = d.dye k := by
    rw [scalarLoss, ← s.lossAt_len]
    exact (div_eq_iff (pow_ne_zero _ d.pos.ne')).mpr (scalar _ ⟨d.pos.le, le_rfl⟩)
  rw [eqn, cell] at price
  obtain ⟨rat, le⟩ := price
  change (d.shell M A).Rational (d.link h x) at rat
  rw [raw, rat.debit_d, EReal.coe_neg, neg_neg, EReal.coe_le_coe_iff, leak, s.lossAt_len]
  exact le_sub_iff_add_le.mpr (le.trans (d.dawn hm (hx i) _))

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
