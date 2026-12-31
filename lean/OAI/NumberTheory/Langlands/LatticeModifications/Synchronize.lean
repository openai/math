module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Synchronizing voltages

When shell outputs for two songs agree at adequate duration, their
straightened voltages are still extremely close at that duration (super-
polynomial precision). Works for approximate agreement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Real Compression EN Digit
variable {K : LabelKit} {Leg : Type} {c : ClockData Leg} [Fintype Leg]
  {R : RateAtlas K} {G : Geo K} {h : Chassis c} {m : Micro} {l : m.Leaf}
  {x : Chip}

/-- Row errors control voltage error. -/
theorem Vibe.voltage_dist_le {u v : Vibe R G h m l}
    (taut : u.Taut x) (var : ∀ r, (u.row r).variance = (v.row r).variance)
    (large : ∀ r, 1 ≤ (u.row r).variance)
    {δ T : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ T)
    (close : let t := x.leafAmp m l * (m.M^2 * T)
      ∀ r, dist ((u.row r).point t) ((v.row r).point t) ≤ δ * t) :
    dist ((u.voltage x).point T) ((v.voltage x).point T) ≤ δ * m.peak * T := by
  apply le_of_sq_le_sq _ (by positivity)
  let t := x.leafAmp m l * (m.M^2 * T)
  calc
    _ ≤ ∑ r, h.rate x m l r * ((δ * t)^2 * (u.row r).variance) := by
      rw [voltage_dist_sq var]
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (h.rate x m l r).2.le
      exact (pow_le_pow_left₀ dist_nonneg (close r) 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) (large r))
    _ = (δ * T * m.M^2)^2 * (u.rowPart x).variance := by
      rw [rowPart_variance, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [rowBeam_variance]
      dsimp only [t]
      ring
    _ ≤ (δ * T * m.M^2)^2 * (u.leaf x).variance := by
      rw [leaf_variance]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (RayBeam.variance_nonneg _)) (sq_nonneg _)
    _ = (δ * T)^2 * (u.voltage x).variance := by
      change _ = (δ*T)^2 * ((m.M^2)^2 * (u.leaf x).variance)
      ring
    _ = _ := by rw [taut.voltage]; ring

namespace Choir

variable {p : Nat.Primes} {Q : Choir R G p} {z : Tuner} {S S' : h.Songs p m l}

/-- Song-level stability, rate-one readings suffice. -/
theorem voltage_close
    (ha : ∀ r, Q.InTune m (h.msg z m l r) (S r))
    (hb : ∀ r, Q.InTune m (h.msg z m l r) (S' r))
    (taut : (Q.vibe z S).Taut x)
    {ε T : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ T)
    (play : let t := x.leafAmp m l * (m.M^2 * T)
      ∀ r, dist (played (Q.model 1) (h.msg z m l r) (S r).Λ (S r).M t)
        (played (Q.model 1) (h.msg z m l r) (S' r).Λ (S' r).M t) ≤ ε * t) :
    dist (((Q.vibe z S).voltage x).point T) (((Q.vibe z S').voltage x).point T) ≤
      (10 * m.soot + ε) * m.peak * T := by
  apply Vibe.voltage_dist_le taut _ _ (by positivity) ht
  · intro t r
    let a := (Q.sing m (h.msg z m l r) (S r)).point t 1
    let b := (Q.sing m (h.msg z m l r) (S' r)).point t 1
    let d := (m.hum (R := R) (G := G) (h.Axis m l r)).point t 1
    change dist (a ⊗ₑ d) (b ⊗ₑ d) ≤ _
    rw [show dist (a ⊗ₑ d) (b ⊗ₑ d) = dist a b from
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [dist_tens_sq]; simp)]
    have htn : 0 ≤ t := by unfold t; positivity
    exact le_trans (dist_triangle4 _ _ _ _) <|
      (add_le_add (add_le_add ((ha r).error 1 htn) (play r))
        ((dist_comm _ b).trans_le ((hb r).error 1 htn))).trans_eq (by simp; ring)
  · intro r
    exact congrArg (· + _) ((ha r).variance_eq.trans (hb r).variance_eq.symm)
  · intro r
    exact le_add_of_le_of_nonneg
      (le_trans (one_le_pow₀ m.lg_gt.le) (ha r).variance.1) (RayBeam.variance_nonneg _)

theorem Valid.voltage_see [ShellAPI] (hq : Q.Valid)
    (hz : ∀ r, (h.msg z m l r).Valid)
    (ha : ∀ r, Q.InTune m (h.msg z m l r) (S r))
    (hb : ∀ r, Q.InTune m (h.msg z m l r) (S' r))
    (sa : ∀ r, StepOn (S r).M (slit p))
    (sb : ∀ r, StepOn (S' r).M (slit p))
    (taut : (Q.vibe z S).Taut x)
    {T : ℝ} (ht : 0 ≤ T)
    (see : ∀ r, (S r).See (S' r) 1 (x.leafAmp m l * (m.M^2 * T))) :
    dist (((Q.vibe z S).voltage x).point T) (((Q.vibe z S').voltage x).point T) ≤
      10 * m.soot * m.peak * T := by
  refine (voltage_close ha hb taut (ε := 0) le_rfl ht ?_).trans_eq (by rw [add_zero])
  intro t r
  have ha := ((hq.player 1).moves (hz r)).see_eq (sa r) (sb r)
    (by positivity) (see r)
  rw [ha, dist_self, zero_mul]

end Choir
end OAI.NumberTheory.Langlands.LatticeModifications
