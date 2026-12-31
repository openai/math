module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.LatticeModifications.Playlist
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusGain
import OAI.NumberTheory.Langlands.LatticeModifications.Sizes
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Playlist fidelity

Error of the actual played trajectory versus the straightened voltage.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter EN Lab Compression ArithmeticIntersections Arith Real

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {m : Micro} {l : m.Leaf}

namespace Choir

variable [ThermalAPI] [ThermalNaturalAPI] [SpliceAPI]
variable {G : Geo K} {Q : Choir R G p} {u : Tuner}
    {S : h.Songs p m l}
variable (hq : Q.Valid)
    (hr : ∀ r, Ripe m (h.msg u m l r)) (hu : Resonant m)
include hq hr hu

lemma player_knob {H : Geo finiteKit} (same : SameConstants H (G.pull (R 1)) 1 1)
    (hs : S.Clear) (x : Chip) :
    (Q.vibe u S).pilot x = h.knob u H x m l := by
  have ha : EN.rate (G.pull (R 1)) (Lab.ofFinite Bool) = log 2 := by
    rw [(hq.good 1).rate]
    change 1 * log (Nat.card Bool) = log 2
    norm_num
  unfold Vibe.pilot Chassis.knob
  rw [ha]
  suffices ((Q.vibe u S).rowPart x).variance = _ by rw [this]
  rw [Vibe.rowPart_variance]
  apply Finset.sum_congr rfl
  intro r _
  rw [Vibe.rowBeam_variance]
  suffices ((Q.vibe u S).row r).variance = h.level u H m l r by rw [this]
  have sing := (hq.inTune hu (hr r) (hs r).1 (hs r).2).variance_eq
  rw [← same.disp] at sing
  unfold Chassis.level
  refine congrArg₂ (· + ·) sing ?_
  rw [hq.hum_variance, Micro.humLevel]
  refine Finset.sum_congr rfl fun s _ => ?_
  simpa using (same.thermal_eq (m.box _ s) zero_le_one).symm

lemma clip_error (hs : S.Clear) (x : Chip) (r : h.Row m l)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (Q.clip u x S r t)
      (repeated (((Q.vibe u S).row r).point t (h.rate x m l r))) ^ 2 ≤
      (5 * m.soot * t)^2 * (h.rate x m l r) := by
  let w := h.rate x m l r
  change dist (_ ⊗ₑ _) (_ ⊗ₑ _) ^ 2 ≤ _
  rw [dist_tens_sq]
  rw [hq.hum _ _ ht, dist_self, zero_pow (by decide), add_zero, dist_comm]
  refine le_trans (pow_le_pow_left₀ dist_nonneg
    ((hq.inTune hu (hr r) (hs r).1 (hs r).2).error w ht) 2) ?_
  rw [mul_pow, sq_sqrt w.prop.le]

lemma player_error {H : Geo finiteKit} (same : SameConstants H (G.pull (R 1)) 1 1)
    (hs : S.Clear) (x : Chip) (a : Ample h x m) {t : ℝ} (ht : 0 ≤ t) :
    dist (Q.player u H x S t) (((Q.vibe u S).voltage x).point t) ≤
      m.lg^20 * (5*m.soot*m.M) * t := by
  rw [player, Vibe.voltage_point, Vibe.leaf_point]
  apply le_of_sq_le_sq _ (by positivity)
  change dist (_ ⊗ₑ _) (_ ⊗ₑ _) ^ 2 ≤ _
  rw [dist_tens_sq, player_knob hq hr hu same hs, dist_self, zero_pow (by decide), zero_add,
    dist_tensPi]
  calc
    _ ≤ (∑ r, (x.leafAmp m l)^2 * h.wt x m l r) * (5*m.soot*m.M*t)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r _
      rw [Vibe.rowBeam_point]
      refine (clip_error hq hr hu hs x r (by positivity)).trans ?_
      rw [h.wt_eq]
      exact le_of_eq (by ring)
    _ ≤ m.lg^40 * _ := mul_le_mul_of_nonneg_right (a.load l) (sq_nonneg _)
    _ = _ := by ring

end Choir

namespace Festival

section Desk
variable {R₀ : Arith} {v : R₀.Place}

/-- A family at the Evals lifts to a regular state. -/
def OnTape (N : Sky K R₀) {A : Lab K}
    (f : (e : v.Eval) → State (N.fiber e) A) : Prop :=
  ∃ z, N.reg z ∧ ∀ e, N.eval e z = f e

namespace OnTape

variable {N : Sky K R₀} [N.Good]
  {A B : Lab K}
  {f : (e : v.Eval) → State (N.fiber e) A} {g : (e : v.Eval) → State (N.fiber e) B}

lemma sun (x : State N.gen A) : OnTape (v := v) N fun e => N.fiberSun e x :=
  ⟨_, Sky.Good.reg_sun .., fun _ => Sky.Good.eval_sun ..⟩

lemma zero : OnTape (v := v) (A := A) N fun _ => 0 :=
  ⟨0, (N.evalGood v).reg_zero _, fun _ => (N.evalGood v).eval_zero ..⟩

lemma tens (h₁ : OnTape N f) (h₂ : OnTape N g) : OnTape N fun e => f e ⊗ₑ g e := by
  obtain ⟨x,hx,rx⟩ := h₁
  obtain ⟨y,hy,ry⟩ := h₂
  refine ⟨_, (N.evalGood v).reg_tens hx hy, fun e => ?_⟩
  rw [(N.evalGood v).eval_tens e hx hy, rx, ry]

lemma gate (h : OnTape N f) (σ : Gate A B) : OnTape N fun e => push σ (f e) := by
  obtain ⟨x,hx,rx⟩ := h
  refine ⟨_, (N.evalGood v).reg_push σ hx, fun e => ?_⟩
  rw [(N.evalGood v).eval_push e σ hx, rx]

lemma parts {ι : Type*} [Fintype ι] {C : ι → Lab K} (p : Parts A C)
    {s : (e : v.Eval) → ∀ i, State (N.fiber e) (C i)}
    (h : ∀ i, OnTape N (fun e => s e i)) :
    OnTape N (fun e => tensPi p (s e)) := by
  classical
  exact tensPi_induct p (fun _ _ q => OnTape N (fun e => q _ (s e))) zero
    (fun i _ _ _ _ ih => (h i).tens ih) (fun _ _ _ ih => ih.gate _)

lemma base (t : ℝ) : OnTape (v := v) N fun e => anchor (N.fiber e) A t := by
  refine ⟨anchor (N.loc v) A t, ?_, fun e => ?_⟩
  · exact (N.evalGood v).reg_warm _ ((N.evalGood v).reg_zero _)
  · change N.eval e (warm 0 _) = warm 0 _
    rw [(N.evalGood v).eval_warm _ _ ((N.evalGood v).reg_zero _), (N.evalGood v).eval_zero]

end OnTape
end Desk

variable {B : Base} {T : PlaceTower} [HaveSys] [LengthComplete B.R.G]

/-- Regularity ingredients:
the trajectory on the finite digital period, and thermal accompaniment. -/
structure Tracks (f : Festival B T R) (p : Nat.Primes) : Prop where
  played (w : PosReal) {ι : Type} [Fintype ι] [DecidableEq ι] {A}
      (z : Msg ι Unit A) (hz : z.Valid)
      (s : Traj p ι) (hs : s.Sane) {t} (ht : 0 ≤ t) :
    OnTape (v := B.prime p) f.sky fun e =>
      repeated (played ((f.choir e).model w) z s.Λ s.M t)
  thermal (w : PosReal) (m : Micro) (ι : Type) [Fintype ι] {t} (ht : 0 ≤ t) :
    OnTape (v := B.prime p) f.sky fun e =>
      repeated (m.thermals (R := R) (G := f.sky.fiber e) ι t w)

lemma onTape_clip {f : Festival B T R} [f.sky.Good]
    (hf : f.Tracks p) (x : Chip) (S : h.Songs p m l) (r)
    (hr : Ripe m (h.msg f.tuner m l r)) (hs : S.Clear) {t} (ht : 0 ≤ t) :
    OnTape f.sky fun e => (f.choir e).clip f.tuner x S r t := by
  let w := h.rate x m l r
  have hz := hf.played w _ hr.valid (S r) (hs r).1 ht
  have hh := hf.thermal w m (h.Axis m l r) ht
  -- push tensor gate on repeated registers
  exact (hz.tens hh).gate ((R w).mul _ _)

theorem recorded_law [ShellAPI] [RipeAPI] [SpliceAPI] [ThermalAPI] [ThermalNaturalAPI]
    (f : Festival B T R) [f.sky.Good] (hf : f.Tracks p) (hc : f.Calibrated p) :
    f.Recorded p := by
  intro Leg _ c h x k
  have small : ∀ᶠ m in comap Micro.M atTop, m.lg^20 * (5*m.soot*m.M) ≤ 1 / m.M^k := by
    apply all_big
    intro I U m hm
    growth unfold [Micro.soot] [hm.scale]
  filter_upwards [small, ample_eventually h x, RipeAPI.ripe_msg h f.tuner]
    with m hm a hr l S hs t ht
  have tape : OnTape f.sky fun e =>
      (f.choir e).player f.tuner (f.sky.gen.pull (R 1)) x S t :=
    (OnTape.base _).tens (OnTape.parts _ fun r =>
      onTape_clip hf x S r (hr l r) hs (by positivity))
  have ok : f.sky.reg (f.recorded x S t) ∧
      ∀ e, f.sky.eval e (f.recorded x S t) =
        (f.choir e).player f.tuner (f.sky.gen.pull (R 1)) x S t :=
    Classical.epsilon_spec tape
  refine ⟨ok.1, ok.2, fun e => ?_⟩
  rw [ok.2]
  refine (Choir.player_error (hc.choir e) (hr l) a.resonant (hc.thermal 1 e) hs x a ht).trans ?_
  simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hm ht

end Festival
end OAI.NumberTheory.Langlands.LatticeModifications
