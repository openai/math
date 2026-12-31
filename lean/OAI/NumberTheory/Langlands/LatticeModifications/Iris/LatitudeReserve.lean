module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Contract.Bid

/-!
# Visibility slope budget after fixing the tariff card

A single bid purchased at the donor works irrespective of the sites.
Its required horizontal width (over aperture) is one of the last rates
chosen; we bake in room to pay both tariff and visibility requirement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Clearance ArithmeticShtukas.Latitude

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def Dealer.bid (d : Dealer S) (p : Nat.Primes) (D : Domain S.clock) : Bid := by
  classical
  exact if h : ∃ b, Contract d p D b then h.choose else Bid.some_good.choose

theorem Dealer.Coverage.contract {d : Dealer S} (hd : d.Coverage)
    {D : Domain S.clock} (g : D.Good) (p : Nat.Primes) :
    Contract d p D (d.bid p D) := by
  classical
  have h := Contract.exists_bid hd g p
  unfold Dealer.bid
  rw [dite_eq_left h]
  exact h.choose_spec

theorem Dealer.bid_good (d : Dealer S) (p : Nat.Primes) (D : Domain S.clock) :
    (d.bid p D).Good := by
  unfold Dealer.bid
  split
  · rename_i h
    exact h.choose_spec.good
  · exact Bid.some_good.choose_spec

namespace Bid

variable (b : Bid) (t : TariffCard)

def threshold : ℚ := (exists_rat_gt (max (t.bar : ℝ) (max b.k (2*b.k + t.bar)))).choose

theorem threshold_gt :
    (t.bar : ℝ) < b.threshold t ∧ b.k < b.threshold t ∧
      2*b.k + t.bar < b.threshold t := by
  rw [← max_lt_iff, ← max_lt_iff]
  exact (exists_rat_gt _).choose_spec

theorem bar_lt : t.bar < b.threshold t := by exact_mod_cast (b.threshold_gt t).1

theorem k_lt : b.k < b.threshold t := (b.threshold_gt t).2.1

variable {b t}

theorem threshold_pays {a u : ℚ} (ha : 0 ≤ a) (hu : b.threshold t * a ≤ u) :
    b.k * (a : ℝ) ≤ u := by
  have le := mul_le_mul_of_nonneg_right (b.k_lt t).le
    (show (0:ℝ) ≤ a by exact_mod_cast ha)
  exact le.trans (by exact_mod_cast hu)

end Bid

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
