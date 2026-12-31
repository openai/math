module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Cash
public import OAI.NumberTheory.Langlands.WaveChoir

import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Quote desks

Interface for realizing geometric shell quotes as probes in the state space.

Below also the exact identities for combining probes across rows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open EN Rates

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {Leg : Type} {c : ClockData Leg}
variable {G : Geo K}

def Chassis.rowDisp (h : Chassis c) (R : RateAtlas K) (G : Geo K) (t : Tuner) (m : Micro)
    (l : m.Leaf) (r : h.Row m l) : ℝ :=
  (h.msg t m l r).disp (G.pull (R 1)) 1

namespace Choir

variable (Q : Choir R G p) (t : Tuner) (h : Chassis c) (m : Micro)

structure Desk (l : m.Leaf) (r : h.Row m l) (σ : ℝ)
    (E : Traj.Env p (h.Axis m l r)) where
  send : Quote E → R.Family G (m.equip (h.Axis m l r))
  pair {q q' : Quote E} (hp : q.Pair q' m.coarse) :
    |dist (send q) (send q') ^ 2 -
      (q.sq q' + h.rowDisp R G t m l r * (q.t - q'.t)^2)| ≤
      m.soot * (max q.t q'.t)^2
  norm {q : Quote E} (hp : q.Lit m.coarse) :
    |dist 0 (send q) ^ 2 -
      (q.normSq + h.rowDisp R G t m l r * q.t^2)| ≤
      m.soot * q.t^2
  short {q : Quote E} (hp : q.Lit m.coarse) :
    dist 0 (send q) ≤ m.lg ^ 7 * q.t
  bill (s : h.Songs p m l) (hs : (s r).Sane) (hb : (s r).Bounded m.coarse)
      {q : Quote E} {u k : ℝ} (hu : 0 < u)
      (hp : q.Heard m u σ (s r) k) (ht : q.t ≤ u * m.M) :
    |((Q.vibe t s).row r).cash (send q) -
      (k + h.rowDisp R G t m l r * q.t)| ≤
      u / m.M ^ 100

structure Trades : Prop where
  disp (l : m.Leaf) (r : h.Row m l) :
    h.rowDisp R G t m l r ∈ Set.Icc (m.lg ^ 4) (m.lg ^ 11)
  desk (l : m.Leaf) (r : h.Row m l) (σ : ℝ)
    (free : h.kick m l r = 0)
    (iso : h.blur m l r = fun _ => σ)
    (E : Traj.Env p (h.Axis m l r)) : Nonempty (Q.Desk t h m l r σ E)

end Choir

namespace Rates

variable [Fintype Leg] {h : Chassis c} (x : Chip) {m : Micro} {l : m.Leaf}

def orchestra (b : ∀ r : h.Row m l, State G (h.rowLab R x m l r)) :
    State G (h.leafLab R x m l) :=
  0 ⊗ₑ tensPi (Lab.Parts.pack _) b

theorem orchestra_zero :
    orchestra (G := G) (R := R) (h := h) (l := l) x (fun _ => 0) = 0 := by
  unfold orchestra Chassis.leafLab
  rw [tensPi_zero, zero_tens_zero]

theorem dist_orchestra (b b' : ∀ r : h.Row m l, State G (h.rowLab R x m l r)) :
    dist (orchestra x b) (orchestra x b') ^ 2 = ∑ r, dist (b r) (b' r) ^ 2 := by
  unfold orchestra Chassis.leafLab
  rw [dist_tens_sq, dist_tensPi, dist_self, sq, zero_mul, zero_add]

theorem cash_orchestra (v : Vibe R G h m l)
    (b : ∀ r : h.Row m l, State G (h.rowLab R x m l r)) :
    (v.voltage x).cash (orchestra x b) =
      m.M ^ 2 * ∑ r, (v.rowBeam x r).cash (b r) := by
  unfold Vibe.voltage Vibe.leaf Vibe.rowPart orchestra Chassis.leafLab
  rw [RayBeam.cash_scale, RayBeam.cash_tens, RayBeam.cash_zero, zero_add,
    RayBeam.cash_pi, abs_of_nonneg (sq_nonneg _)]

variable (b b' : ∀ r : h.Row m l, R.Family G (m.equip (h.Axis m l r)))

/-- Combine probes from unbroken rows. -/
def stage : State G (h.leafLab R x m l) :=
  orchestra x (fun r => repeated (b r (h.rate x m l r)))

theorem stage_zero :
    stage (G := G) (R := R) (h := h) (l := l) x (fun _ => 0) = 0 :=
  orchestra_zero ..

theorem dist_stage :
    dist (stage x b) (stage x b') ^ 2 = ∑ r, h.rate x m l r * dist (b r) (b' r) ^ 2 := by
  unfold stage
  erw [dist_orchestra]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact RateAtlas.Family.dist_sq_apply ..

theorem dist_zero_stage :
    dist 0 (stage x b) ^ 2 = ∑ r, h.rate x m l r * dist 0 (b r) ^ 2 := by
  rw [← stage_zero, dist_stage]

theorem cash_stage (v : Vibe R G h m l) :
    (v.voltage x).cash (stage x b) =
      ∑ r, h.wt x m l r * x.leafAmp m l * (v.row r).cash (b r) := by
  erw [stage, cash_orchestra, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold Vibe.rowBeam Chassis.rowLab
  rw [RayBeam.cash_scale, RayBeam.cash_take, abs_of_pos (by positivity),
    h.wt_eq]
  ring

end Rates
end OAI.NumberTheory.Langlands.LatticeModifications
