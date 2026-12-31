module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Song.TourCourse
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourSpin
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourMotor
import OAI.NumberTheory.Langlands.Harness

/-!
# Departure: launching the course flights along the slit
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup Real Digit Fr
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p}
  {W : World} {G B : Fuel} {σ : Type} {r : ℝ}

namespace Song

variable {s : Song l}

namespace Course

variable (q : Course s σ) (d : s.Cuts)

private def current (u : ℝ) :=
  (q.code (d.slab u)).map (d.jump u)

private def flight (u : ℝ) (x : Card s) :
    Flight p s.spec.width s.spec.Wire s.spec.Lane s.Axis where
  plan := (q.current d u).plan (q.load x)
  mid := (s.path x.site).M u
  anchor := d.anchor u x.site
  start := d.up u (s.home (d.slab u) x.site)
  dest := d.up u (q.dest (d.slab u) x)

private lemma step : StepOn (q.flight d) (slit p) :=
  (d.step.pair (d.step_anchor.pair s.step_mid)).map fun z x =>
   show Flight p s.spec.width s.spec.Wire s.spec.Lane s.Axis from {
    plan := ((q.code z.1.1).map (s.jump z.1.2)).plan (q.load x)
    mid := z.2.2 x.site
    anchor := z.2.1 x.site
    start := (s.jump z.1.2).lat ∘ s.home z.1.1 x.site
    dest := (s.jump z.1.2).lat ∘ q.dest z.1.1 x
  }

namespace Runs
variable {q} (H : q.Runs G W) (U : s.Runway G B W) (SE : s.Seated)
  (P : Pilot p s.rack W B)
  {x y : Card s} {u : ℝ}

include H U SE

private lemma fly (hx : x.Legal W) (hu : u ∈ slit p) :
    (q.flight d u x).Legal s.rack W B := by
  have lic : (q.current d u).License B W.N :=
    (H.license _).map _ (U.bounds hu (d.hit u))
  exact ⟨(q.current d u).legal lic U.cal.ok (H.legal hx),
    (q.current d u).route lic ((H.walk hx _).map _ _), SE d u x.site⟩

private def ride (q : Course s σ) (d : s.Cuts) (P : Pilot p s.rack W B)
    (x : Card s) : Ride p s.Axis :=
  ⟨fun u => P.fly (q.flight d u x)⟩

private lemma valid (hx : x.Legal W) :
    (ride q d P x).Valid (s.path x.site) (B.gear W (Bell.factor s.Axis)) where
  step := (q.step d).map fun f => P.fly (f x)
  pass _ hu := P.valid (H.fly d U SE hx hu)
  mid _ := rfl

private lemma plain (hx : x.Legal W) (hb : x.Bare) : (ride q d P x).Plain :=
  fun u hu => P.plain (H.fly d U SE hx hu) ((q.current d u).bare (H.bare hb))

private lemma bases (hx : x.Legal W) (hy : y.Legal W) :
    (ride q d P x).base = (ride q d P y).base :=
  listen.congr fun u hu => P.flat (H.fly d U SE hx hu) (H.fly d U SE hy hu)
    ((q.current d u).key (H.flat x y))

private lemma points (hx : x.Legal W) (hu : u ∈ slit p) :
    ((ride q d P x).run u).score =
    (p.val : ℝ) ^ (d.loc u).2 * (q.code (d.slab u)).ask (q.load x).value :=
  (P.score (H.fly d U SE hx hu)).trans
    (((q.current d u).score (H.legal hx)).trans (Code.ask_map ..))

private lemma total (hx : x.Legal W) :
    (ride q d P x).score = exp (-s.slice.shift) * q.net (q.load x).value := by
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have a (u) (hu : u ∈ slit p) (w k) (hk : (s.slab w).Hit p k (u + s.slice.shift)) :
      exp u * ((ride q d P x).run u).score =
        0 + exp (u + k * logP p) * (q.code w).ask (q.load x).value := by
    obtain ⟨rfl, rfl⟩ := (cover U.ready).unique (d.hit u) hk
    rw [H.points d U SE P hx hu, zero_add, exp_add, logP,
      mul_comm _ (log _), ← rpow_def_of_pos hp, rpow_intCast, mul_assoc]
  have e := ((cover U.ready).totals s.slice.shift (fun _ => 0) _ a).eq
  simpa only [mul_zero, zero_add, Ride.score, listen, net, Finset.mul_sum, mul_assoc] using e

private lemma paired (hr : r ∈ Set.Icc 0 W.P) (hx : x.Legal W) (hy : y.Legal W) (j : Card.Link W r x y) :
    Ride.Link (B.gear W (Bell.factor s.Axis)) (W.t r) (ride q d P x) (ride q d P y) ∧
    |(ride q d P y).score - (ride q d P x).score - s.price (y.volt - x.volt)| ≤
      exp (-s.slice.shift) * (W.err * r) / 2 := by
  constructor
  · intro u hu
    refine P.link hr (H.fly d U SE hx hu) (H.fly d U SE hy hu)
      ⟨(q.current d u).link (H.link hr j), ?_, ?_⟩ <;> simp [flight, j.site]
  · have e (φ ψ) : q.net (φ - ψ) = q.net φ - q.net ψ := by
      simp [net, Code.ask_sub, mul_sub, Finset.sum_sub_distrib]
    rw [H.total d U SE P hx, H.total d U SE P hy, price, ← mul_sub, ← e, ← mul_sub,
      abs_mul, abs_of_pos (exp_pos _), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (H.estimate hr hx hy j) (exp_pos _).le

private lemma rings {x : X.Pt → Card s} (h : Card.Lit X x) (hx : ∀ z, (x z).Legal W) :
    Ride.Ringing X (ride q d P ∘ x) where
  step := (q.step d).map fun f z => P.fly (f (x z))
  pass u hu := P.ringing
    ⟨(q.current d u).lit (H.lit h), fun z w => d.anchor_eq u (h.label z w),
      fun i => (d.jump u).gleam (H.dest h _ i)⟩ (fun z => H.fly d U SE (hx z) hu)

public theorem season_of_seated [HaveKinematics] (hc : s.Chime W) :
    Nonempty (Season s W) := by
  obtain ⟨d⟩ := cuts U.ready
  obtain ⟨r, h⟩ := Rotor.exists_sound s.rack p
  let P : Pilot p s.rack W B := ⟨r, h, U.cal.ok, U.ok⟩
  exact ⟨{
    gear := B.gear W (Bell.factor s.Axis)
    cal := U.cal
    ride := ride q d P
    sane x := l.kinematics.sane x.realized U.ready _ _
    valid := H.valid d U SE P
    plain := H.plain d U SE P
    flat := H.bases d U SE P
    compare hr := H.paired d U SE P hr
    lit h hx := ⟨H.rings d U SE P h hx, hc h hx⟩
  }⟩

omit SE
open Coil
public theorem season [HaveKinematics] [HaveBridge] (hc : s.Chime W) :
    Nonempty (Season s W) := by
  refine H.season_of_seated U (seated U.ready ?_) hc
  intro d u g
  let k := (d.loc u).2
  have hp : (0 : ℝ) < (p.val : ℝ) ^ k := zpow_pos (Nat.cast_pos.mpr p.prop.pos) _
  have m (t : ℝ) : Mate t 1 (d.split u) := by
    have e := (l.integral_splitBasis s.b (t / (p.val : ℝ) ^ k)).symm.twist k
    rwa [mul_div_cancel₀ _ hp.ne', map_one] at e
  obtain ⟨a, ha⟩ := all_mate_iff.mp m
  rw [inv_one, one_mul] at ha
  rw [← ha]
  exact Lens.deck_mul ..

end Runs
end Course
end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
