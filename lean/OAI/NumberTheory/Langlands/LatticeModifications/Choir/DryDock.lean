module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trades

import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Dry trading

The spectator-free version of a quote desk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real Rates Traj Compression EN

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {G : Geo K} {Q : Choir R G p}
  {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}
  {Leg : Type} {c : ClockData Leg} {h : Chassis c} {t : Tuner}
  {m : Micro}

namespace Choir

/-- Shipping probes from a fixed environment, no spectator. -/
structure Dock (Q : Choir R G p) (m : Micro) (σ : ℝ) (z : Msg ι Unit M)
    (E : Env p ι) where
  send : Quote E → R.Family G M
  pair {q q' : Quote E} (hp : q.Pair q' m.coarse) :
    |dist (send q) (send q') ^ 2 -
      (q.sq q' + z.disp (G.pull (R 1)) 1 * (q.t - q'.t)^2)| ≤
      m.soot * (max q.t q'.t)^2
  norm {q : Quote E} (hp : q.Lit m.coarse) :
    |dist 0 (send q) ^ 2 -
      (q.normSq + z.disp (G.pull (R 1)) 1 * q.t^2)| ≤
      m.soot * q.t^2
  short {q : Quote E} (hp : q.Lit m.coarse) :
    dist 0 (send q) ≤ m.lg ^ 7 * q.t
  bill {x : Traj p ι} (hs : x.Sane) (hb : x.Bounded m.coarse)
      {q : Quote E} {u k : ℝ} (hu : 0 < u)
      (hp : q.Heard m u σ x k) (ht : q.t ≤ u * m.M) :
    |(Q.sing m z x).cash (send q) -
      (k + z.disp (G.pull (R 1)) 1 * q.t)| ≤
      u / m.M ^ 100

structure Port (Q : Choir R G p) (m : Micro) (σ : ℝ) (z : Msg ι Unit M) : Prop where
  disp : z.disp (G.pull (R 1)) 1 ∈ Set.Icc (m.lg ^ 4) (m.lg ^ 11)
  variance {x : Traj p ι} (hs : x.Sane) (hb : x.Bounded m.coarse) :
    (Q.sing m z x).variance = z.disp (G.pull (R 1)) 1
  dock (E : Env p ι) : Nonempty (Q.Dock m σ z E)

structure DryTrades (Q : Choir R G p) (t : Tuner) (h : Chassis c) (m : Micro) : Prop where
  disp (l : m.Leaf) (r : h.Row m l) :
    h.rowDisp R G t m l r ∈ Set.Icc (m.lg ^ 4) (m.lg ^ 11)
  port (l : m.Leaf) (r : h.Row m l) (σ : ℝ)
    (free : h.kick m l r = 0)
    (iso : h.blur m l r = fun _ => σ) :
      Q.Port m σ (h.msg t m l r)

open RateAtlas.Family

private lemma spectator {A B} (r : RayBeam (R.Family G A)) (s : RayBeam (R.Family G B))
    (x : R.Family G A) :
    (beamTens r s).cash (tens x 0) = r.cash x := by
  apply RayBeam.cash_eq
  intro u _
  change dist 0 (r.point u 1 ⊗ₑ s.point u 1)^2 -
    dist (x 1 ⊗ₑ 0) (r.point u 1 ⊗ₑ s.point u 1)^2 =
      dist 0 (r.point u 1)^2 - dist (x 1) (r.point u 1)^2
  rw [← zero_tens_zero,dist_tens_sq,dist_tens_sq]
  ring

theorem DryTrades.trades (hq : Q.DryTrades t h m) : Q.Trades t h m := by
  refine ⟨hq.disp,?_⟩
  intro l r σ free iso E
  obtain ⟨d⟩ := (hq.port l r σ free iso).dock E
  let z := h.msg t m l r
  let X := R.Family G (m.equip (h.Axis m l r))
  let send (q : Quote E) : X := tens (d.send q) 0
  have ds (q q' : Quote E) :
      dist (send q) (send q') ^ 2 = dist (d.send q 1) (d.send q' 1)^2 := by
    change dist (_ ⊗ₑ 0) (_ ⊗ₑ 0) ^ 2 = _
    rw [dist_tens_sq,dist_self,pow_two (0:ℝ),zero_mul,add_zero]
  have dn (q : Quote E) : dist 0 (send q) ^ 2 = dist 0 (d.send q 1)^2 := by
    change dist 0 (_ ⊗ₑ 0) ^ 2 = _
    rw [← zero_tens_zero,dist_tens_sq,dist_self,pow_two (0:ℝ),zero_mul,add_zero]
  refine ⟨⟨send,?_,?_,?_,?_⟩⟩
  · intro q q' hp
    rw [ds]
    exact d.pair hp
  · intro q hp
    rw [dn]
    exact d.norm hp
  · intro q hp
    exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (dn q)).trans_le (d.short hp)
  · intro x hx hb q u k hu hp ht
    change |(beamTens (Q.sing m z (x r)) (m.hum _)).cash (tens (d.send q) 0) - _| ≤ _
    rw [spectator]
    exact d.bill hx hb hu hp ht

end Choir
end OAI.NumberTheory.Langlands.LatticeModifications
