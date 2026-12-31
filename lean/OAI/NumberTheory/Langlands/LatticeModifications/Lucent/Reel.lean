module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetFlag
public import OAI.NumberTheory.Langlands.LatticeModifications.JetRay

/-!
# Radial laws with monomial rates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


variable {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X} {d : ℕ}

structure Reel (a : Shutter X) (d : ℕ) where
  showAt : ℝ → Beam (Snapshot a)
  density : ℝ
  rate : ℝ → ℝ
  price {p : ℝ} : 0 < p → rate p = density * (p ^ d / d.factorial)
  zero : rate 0 = 0
  law : RadialLaw showAt rate

def flange (d : ℕ) (p : ℝ) := max (0^d) p

lemma le_flange (d p) : p ≤ flange d p := le_max_right ..

lemma flange_nonneg (d p) : 0 ≤ flange d p :=
  le_trans (pow_nonneg le_rfl d) (le_max_left ..)

lemma flange_mono (d) : Monotone (flange d) := fun _ _ h => max_le_max le_rfl h

lemma flange_eq {p} (hd : 0 < d) (hp : 0 ≤ p) : flange d p = p := by
  rw [flange, zero_pow hd.ne', max_eq_right hp]

namespace Reel
variable (r : Reel a d)

lemma price_flange {p} (hp : 0 ≤ p) :
    r.rate (flange d p) = r.density * (p ^ d / d.factorial) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [flange, r.price (lt_of_lt_of_le (by simp) (le_max_left _ _ : _ ≤ flange 0 p))]
    simp
  · rw [flange_eq hd hp]
    rcases hp.eq_or_lt with rfl | hp
    · rw [r.zero, zero_pow hd.ne', zero_div, mul_zero]
    · exact r.price hp

variable [ELengthComplete C]

def flag : JetFlag a d where
  u := r.density
  shaft p := r.law.jet (flange d p)
  mono h _ := r.law.win_mono (flange_mono d h) le_rfl
  rate h := (r.law.rate_jet _).trans (r.price_flange h.le)
  zero h := by rw [r.law.rate_jet, flange_eq h le_rfl, r.zero]

lemma length {p w : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) :
    rk (r.flag.cut p w) = w * (r.density * (p ^ d / d.factorial)) := by
  change rk ((r.law.jet (flange d p)).win w) = _
  rw [Shaft.length _ hw, r.law.rate_jet, r.price_flange hp]

lemma zero_raw (w) : (r.law.jet 0).win w = ⊥ := by
  refine le_bot_iff.mp ((Shaft.mono _ (le_max_left w 0)).trans ?_)
  rw [← gap_eq_zero, gap_eq, sup_bot_eq, Shaft.length _ (le_max_right ..),
    r.law.rate_jet, r.zero, mul_zero]
  simp

end Reel

variable [ELengthComplete C] {C' C'' : Ac} [Abel C'] [Abel C'']
  [EMeasured C'] [EMeasured C''] [ELengthComplete C'] [ELengthComplete C'']
  {Y : C'} {Z : C''} {b : Shutter Y} {c : Shutter Z}

open Snapshot

lemma reels_pair {s : SnapSplit a b c} (hs : s.Closed)
    {x : Reel a d} {y : Reel b d} {z : Reel c d}
    (h : ∀ t, 0 < t → ∀ u v, s.Sees (x.showAt t u) (y.showAt t v) (z.showAt t (u+v))) :
    s.Jets x.flag y.flag z.flag := by
  have pair (p q r w) (hr : r ≤ p + q) :
      s.Sees ((x.law.jet p).win w) ((y.law.jet q).win w) ((z.law.jet r).win w) := by
    apply hs
    intro ε hε
    obtain ⟨_, ⟨t, (ht : 0 < t), rfl⟩, hg⟩ := (z.law.isJet r).approx w ε hε
    have hr' := (z.showAt t).mono
      ((mul_le_mul_of_nonneg_left hr ht.le).trans_eq (mul_add ..))
    refine ⟨_, _, _, s.sees_film (s.sees_mono (h t ht _ _) le_rfl le_rfl hr') w,
      ?_, ?_, hg.le⟩
    · exact le_of_eq_of_le (gap_eq_zero.mpr (x.law.holds p ht le_rfl w)) hε.le
    · exact le_of_eq_of_le (gap_eq_zero.mpr (y.law.holds q ht le_rfl w)) hε.le
  constructor
  · intro p q r _ _ hr w
    change s.Sees ((x.law.jet (flange d p)).win w) ((y.law.jet (flange d q)).win w)
      ((z.law.jet (flange d r)).win w)
    exact pair _ _ _ _ (max_le
      (le_trans (le_max_left ..) (le_add_of_nonneg_right (flange_nonneg d q)))
      (hr.trans (add_le_add (le_flange d p) (le_flange d q))))
  · intro u v hu hv L _
    let k := flange d L
    have hl := pair k 0 k (u+v) (by simp)
    have hr := pair 0 k k (u+v) (by simp)
    rw [y.zero_raw] at hl
    rw [x.zero_raw] at hr
    let A := x.law.jet k
    let B := y.law.jet k
    let D := z.law.jet k
    change s.Test (A.win u).val (B.win v).val (D.win (u+v)).val
    rw [← A.film (le_add_of_nonneg_right hv : u ≤ u+v),
      ← B.film (le_add_of_nonneg_left hu : v ≤ u+v),
      val_film, val_film, inf_comm, inf_comm (B.win _).val]
    refine s.clip hl hr ?_
    rw [← Mor.pull_bot, ← Mor.pull_bot, s.balance hu hv,
      ← val_lower, D.killed]
    exact s.ram.top ..

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
