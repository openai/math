module

public import OAI.NumberTheory.Langlands.LatticeModifications.Choir.DryDock
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.QuoteCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big

import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Desk construction
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real Rates Traj Compression EN
open scoped Matrix.Norms.Operator

namespace Rates

open ArithmeticIntersections

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}

@[expose] public def Sharp (m : Micro) (σ : ℝ) (z : Msg ι Unit M) : Prop :=
  ∀ {p : Nat.Primes} {H : Geo finiteKit} {P : Meters.PhysicalModel p H},
    Player P 1 → ∀ {x y : Traj p ι},
    StepOn x.M (Digit.slit p) → StepOn y.M (Digit.slit p) →
    ∀ {g d}, 0 ≤ d → x.See y g d → ‖g.val - 1‖ ≤ σ / (m.bandwidth * m.M^500) →
    dist (played P z x.Λ x.M d) (played P z y.Λ y.M d) ≤ d / m.M^130

end Rates

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {G : Geo K} {Q : Choir R G p}
  {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit} {E : Env p ι}
  {m : Micro}

namespace Choir

private def ship (Q : Choir R G p) (z : Msg ι Unit M) (q : Quote E) : R.Family G M :=
  Classical.epsilon fun x => ∀ w, x w = E.run (Q.model w) z q.t q.pay

private def alone {A} (r : RayBeam (R.Family G A)) :
    RayBeam (State (G.pull (R 1)) A) where
  point t := r.point t 1
  variance := r.variance
  start := by rw [r.start]; rfl
  ray hs ht := r.ray hs ht

private lemma eq_alone {A} (r : RayBeam (R.Family G A)) (x : R.Family G A) :
    r.cash x = (alone r).cash (x 1) :=
  RayBeam.cash_eq fun _ _ => rfl

variable [ShellAPI] [SpliceAPI]

private lemma ship_eq (h : Q.Valid) {z : Msg ι Unit M} (hz : z.Valid)
    {q : Quote E} {b} (hq : q.Lit b) :
    ∀ w, ship Q z q w = E.run (Q.model w) z q.t q.pay := by
  obtain ⟨_,_,_,fit⟩ := hq
  let v w := E.run (Q.model w) z q.t q.pay
  refine Classical.epsilon_spec (p := fun x : R.Family G M => ∀ w, x w = v w)
    ⟨⟨v,?_⟩,fun _ => rfl⟩
  intro a b w e
  let := h.split
  have ok (v) := ((h.player v).moves hz).read_ok E fit.nonneg fit.window
  have join : R.joinState e (E.read (Q.model a) q.pay) (E.read (Q.model b) q.pay)
      = E.read (Q.model w) q.pay := h.join ..
  unfold v Env.run
  rw [← join]
  exact (SpliceAPI.splice (R.splice G e) (ok a) (ok b) (h.good w)).2.1.symm

variable [Digit.ShellAPI] [Fr.API p.val]

private lemma bill (hq : Q.Valid) {z : Msg ι Unit M} {σ} (hs : Sharp m σ z)
    (hz : Ripe m z) (hf : Resonant m) (hm : BrashM m)
    {q : Quote E} {x : Traj p ι} (hx : x.Sane) (hb : x.Bounded m.coarse)
    {u k : ℝ} (hu : 0 < u) (hp : q.Heard m u σ x k)
    (ht : q.t ≤ u * m.M)
    (ha : dist 0 (ship Q z q 1) ≤ m.lg ^ 7 * q.t) :
    |(alone (Q.sing m z x)).cash (ship Q z q 1) -
      (k + z.disp (G.pull (R 1)) 1 * q.t)| ≤ u / m.M ^ 100 := by
  have tune := hq.inTune hf hz hx hb
  rw [ship_eq hq hz.valid hp.lit] at ha ⊢
  obtain ⟨y,g,hxy,hg,hy,rfl⟩ := hp
  let D := span m u
  have hD : 0 < D := by unfold D span; positivity
  have htd : q.t ≤ D/2 := by
    growth unfold [span] [hu,ht,hm]
  have sh : ShellLaws m m.coarse (Q.model 1) 1 z := hf.shell (hq.player 1) hz
  have soot : m.soot ≤ (m.M ^ 1000)⁻¹ := by
    have big : 1000 * m.lg ≤ m.lg ^ 2 := by growth [hm]
    growth unfold [Micro.soot] [hm,big]
  rw [← mul_le_mul_iff_right₀ hD]
  refine (Quote.cash_bound sh hD hy htd _ ha
    (L := D / m.M^120) ?_).trans ?_
  · intro d hd hd'
    have sharp := hs (hq.player 1) hx.step hy.1.bounds.step hd (hxy.mono hd') hg
    refine (dist_triangle ..).trans ((add_le_add (tune.error 1 hd) sharp).trans ?_)
    rw [show (1 : PosReal).val = 1 from rfl, sqrt_one]
    growth [hm,hd,hd',soot]
  · have : 0 ≤ q.t := let ⟨_,_,_,f⟩ := hy.lit; f.nonneg
    growth unfold [span] [hm,this,ht,hu,soot]

public lemma Valid.port (hq : Q.Valid) {z : Msg ι Unit M} {σ} (hs : Sharp m σ z)
    (hz : Ripe m z) (hf : Resonant m) (hm : BrashM m) :
    Q.Port m σ z := by
  have sh : ShellLaws m m.coarse (Q.model 1) 1 z := hf.shell (hq.player 1) hz
  refine ⟨sh.disp, fun hx hb => (hq.inTune hf hz hx hb).variance_eq,?_⟩
  intro E
  let send : Quote E → R.Family G M := ship Q z
  have ds (q q' : Quote E) :
      dist (send q) (send q') ^ 2 = dist (ship Q z q 1) (ship Q z q' 1)^2 := rfl
  have dn (q : Quote E) : dist 0 (send q) ^ 2 = dist 0 (ship Q z q 1)^2 := rfl
  have short {q : Quote E} (hp : q.Lit m.coarse) :
      dist 0 (ship Q z q 1) ≤ m.lg ^ 7 * q.t := by
    rw [ship_eq hq hz.valid hp, dist_comm]
    obtain ⟨_,_,b,f⟩ := hp
    refine le_of_sq_le_sq ((sh.fit_norm_le b f).trans_eq (by ring)) ?_
    exact mul_nonneg (by positivity) f.nonneg
  refine ⟨⟨send,?_,?_,?_,?_⟩⟩
  · rintro q q' ⟨_,_,b,f,f'⟩
    rw [ds,ship_eq hq hz.valid (q := q) ⟨_,_,b,f⟩,ship_eq hq hz.valid (q := q') ⟨_,_,b,f'⟩]
    unfold Quote.sq
    convert sh.fit_pair b f f' using 1
    · congr 2
      ring
    · ring
  · intro q hp
    rw [dn,ship_eq hq hz.valid hp,dist_comm]
    obtain ⟨_,_,b,f⟩ := hp
    unfold Quote.normSq
    convert sh.fit_norm b f using 1
    · congr 2
      ring
    · ring
  · exact short
  · intro x hx hb q u k hu hp ht
    rw [eq_alone]
    exact bill hq hs hz hf hm hx hb hu hp ht (short hp.lit)

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c} {t : Tuner}

public theorem Valid.dryTrades (hq : Q.Valid) (hf : Resonant m) (hm : BrashM m)
    (hr : ∀ l r, Ripe m (h.msg t m l r))
    (hs : ∀ l r σ, h.kick m l r = 0 → h.blur m l r = (fun _ => σ) →
      Sharp m σ (h.msg t m l r)) :
    Q.DryTrades t h m := by
  refine ⟨fun l r => (hf.shell (hq.player 1) (hr l r)).disp, ?_⟩
  intro l r σ free iso
  exact hq.port (hs l r σ free iso) (hr l r) hf hm

public theorem Valid.trades (hq : Q.Valid) (hf : Resonant m) (hm : BrashM m)
    (hr : ∀ l r, Ripe m (h.msg t m l r))
    (hs : ∀ l r σ, h.kick m l r = 0 → h.blur m l r = (fun _ => σ) →
      Sharp m σ (h.msg t m l r)) :
    Q.Trades t h m :=
  (hq.dryTrades hf hm hr hs).trades

end Choir
end OAI.NumberTheory.Langlands.LatticeModifications
