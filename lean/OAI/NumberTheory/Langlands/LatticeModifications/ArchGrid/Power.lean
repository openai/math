module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Warp
public import OAI.NumberTheory.Langlands.LatticeModifications.MeshSwitch
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Voltage normalization of the displacement estimates
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Compression EN Real Matrix

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  (h : Chassis c) (q : Gears) (x : Chip) (m : Micro) (l : m.Leaf)

/-- Scale from price time to singing time. -/
def tick : ℝ := x.leafAmp m l * m.M ^ 2

lemma tick_pos : 0 < tick x m l := by unfold tick; positivity

positivity_by tick _ _ _ using tick_pos

/-- Scale from singing speed to voltage speed. -/
def loud (r : h.Row m l) : ℝ := m.M * x.leafAmp m l * √(h.wt x m l r)

lemma loud_pos (r : h.Row m l) : 0 < loud h x m l r := by unfold loud; positivity

positivity_by loud _ _ _ _ _ using loud_pos

lemma loud_eq (r : h.Row m l) :
    loud h x m l r = √(h.rate x m l r).val * tick x m l := by
  rw [loud,h.wt_eq,sqrt_mul (sq_nonneg _), sqrt_sq m.M_pos.le, tick]
  ring

lemma loud_kick (j : Fin h.g) :
    loud h x m none (.inl j) * q.lam m = slope q x m := by
  unfold slope Gears.scan loud
  rw [← mul_assoc,← mul_assoc]
  rfl

def cycle (m : Micro) : ℝ := m.M ^ (-0.695 : ℝ)

structure Settings (h : Chassis c) (t : Tuner) (q : Gears) (x : Chip) (m : Micro) : Prop where
  kick : KickSettings t q x m
  quiet : QuietSettings q x m
  big : Resonant m
  small : tiny m ≤ 1/2
  cycle_le : cycle m ≤ 1
  base (b : c.Summand) (i) : ‖t.base m (h.Ax b) i‖ ≤ band m
  ripe (l : m.Leaf) (r) : RipeAt m m.coarse (h.msg t m l r)
  kick_error (j : Fin h.g) :
    loud h x m none (.inl j) * (playErr (h.Ax none) m (tiny m) +
      2 * thermalC * (t.d.val * cycle m)^2) + tiny m ≤ m.M ^ (-0.35 : ℝ)
  quiet_error (l : m.Leaf) (r) :
    loud h x m l r * playErr (h.Axis m l r) m (tiny m) ≤ m.M ^ (-0.001 : ℝ)
  det_error :
    loud h x m none (.inr none) * playErr (h.Ax none) m (detectorError m) ≤
      m.M ^ (-0.001 : ℝ)

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K} {p : Nat.Primes}

structure Drive (h : Chassis c) (t : Tuner) (q : Gears) (x : Chip) (m : Micro)
    (Q : Choir R G p) : Prop extends Settings h t q x m where
  valid : Q.Valid
  speed_eq : speed (G.pull (R 1)) 1 (t.scale m) = q.lam m

variable {h m q x l} {Q : Choir R G p} {t : Tuner}

lemma point (T : h.Songs p m l) (r) (d : ℝ) :
    ((Q.vibe t T).rowVol x r).point d =
      repeated ((Q.sing m (h.msg t m l r) (T r)).point (tick x m l * d) (h.rate x m l r) ⊗ₑ
        (m.hum (G := G) (R := R) (h.Axis m l r)).point (tick x m l * d) (h.rate x m l r)) := by
  rw [Vibe.rowVol]
  simp only [RayBeam.scale]
  rw [abs_of_nonneg (sq_nonneg _), Vibe.rowBeam_point, tick, mul_assoc]
  rfl

lemma compare (T U : h.Songs p m l) (r) (d : ℝ) :
    dist (((Q.vibe t T).rowVol x r).point d)
      (((Q.vibe t U).rowVol x r).point d) =
      √(h.rate x m l r).val *
      dist ((Q.sing m (h.msg t m l r) (T r)).point (tick x m l * d))
        ((Q.sing m (h.msg t m l r) (U r)).point (tick x m l * d)) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [point,point]
  unfold Chassis.rowLab Micro.equip
  rw [dist_repeated,dist_tens_sq,RateAtlas.Family.dist_sq_apply,dist_self,
    zero_pow (by decide : 2 ≠ 0), add_zero, mul_pow, sq_sqrt (h.rate ..).property.le]

private theorem combine {a b c main voltage step z slope r tick d ε δ E : ℝ}
    (hstep : |slope * step - z| ≤ δ) (hs : 0 ≤ slope)
    (ht : 0 ≤ d) (hr : 0 ≤ r)
    (hb : b = r * tick) (hsa : b * a = slope)
    (herr : b * c + δ ≤ ε)
    (he : |main - a * |step| * (tick * d)| ≤ E * (tick * d))
    (hbias : E ≤ c) (hk : 0 ≤ tick)
    (hvoltage : voltage = r * main) :
    |voltage - d * abs z| ≤ d * ε := by
  have y : |slope * |step| - abs z| ≤ δ := by
    simpa [abs_mul,abs_of_nonneg hs] using (abs_abs_sub_abs_le_abs_sub ..).trans hstep
  refine (abs_sub_le _ (d * (slope * |step|)) _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left herr ht))
  rw [mul_add]
  apply add_le_add
  · rw [← hsa,hb,hvoltage]
    convert mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hbias
      (mul_nonneg hk ht))) hr using 1
    · rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr]
      congr 1
      ring
    · ring
  · rw [← mul_sub,abs_mul,abs_of_nonneg ht]
    gcongr

structure Together (T U : h.Songs p m l) (r : h.Row m l) (A : GL (h.Axis m l r) ℝ)
    (x : Chip) (d : ℝ) : Prop where
  left : (T r).Sane ∧ (T r).Bounded m.coarse
  right : (U r).Sane ∧ (U r).Bounded m.coarse
  pos : 0 ≤ d
  see : (T r).See (U r) A (tick x m l * d)

namespace Drive
variable (cfg : Drive h t q x m Q) {d : ℝ}
include cfg

lemma witness {T U : h.Songs p m l} {r : h.Row m l} {A}
    (hp : Together T U r A x d) :
    Testimony Q m (h.msg t m l r) (T r) (U r) A (tick x m l * d) :=
  ⟨cfg.valid, cfg.big, cfg.small, cfg.ripe l r, hp.left, hp.right,
    mul_nonneg (tick_pos ..).le hp.pos, hp.see⟩

variable [ShellAPI] [RealAPI] [ReadAPI] [SpliceAPI]

theorem smooth [ThermalAPI] {T U : h.Songs p m none} {j : Fin h.g}
    {A : GL (h.Ax none) ℝ} (hp : Together T U (.inl j) A x d)
    {z} (hf : Snug m h.dst h.src (scale q x m) z A) (hz : ‖z‖ ≤ cutoff m) :
    |dist (((Q.vibe t T).rowVol x (.inl j)).point d)
        (((Q.vibe t U).rowVol x (.inl j)).point d) - d * abs (z j)| ≤ d * m.M ^ (-0.35 : ℝ) := by
  obtain ⟨k,moved,hk,size⟩ := cfg.kick.displace hf hz (cfg.base none) j
  have e := (cfg.witness hp).kick (s := wheel h t m j) rfl (size.trans cfg.cycle_le) moved
  rw [show (wheel h t m j).scale = t.scale m from rfl, cfg.speed_eq] at e
  refine combine hk (slope_pos ..).le hp.pos (sqrt_nonneg _)
    (loud_eq h x m none (.inl j)) (loud_kick ..) (cfg.kick_error j)
    e ?_ (tick_pos ..).le (compare ..)
  rw [← sq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have b := zero_lt_one.trans_le one_le_thermalC
  apply add_le_add le_rfl
  change 2 * thermalC * (t.d.val * |(t.scale m).step k|)^2 ≤ _
  gcongr
  exact size

open scoped Matrix.Norms.Operator

theorem mute {T U : h.Songs p m l} {r : h.Row m l} {A}
    (hp : Together T U r A x d)
    (hk : h.kick m l r = 0) {a : ℝ} (ha : 0 < a) (hσ : ∀ i, h.blur m l r i = a)
    {b δ : ℝ} (hb : ‖A.val - 1‖ ≤ b) (hs : b ≤ tiny m)
    (hd : 0 ≤ δ) (hw : b * band m ≤ δ * a)
    (he : loud h x m l r * playErr (h.Axis m l r) m δ ≤ m.M ^ (-0.001 : ℝ)) :
    dist (((Q.vibe t T).rowVol x r).point d)
      (((Q.vibe t U).rowVol x r).point d) ≤ d * m.M ^ (-0.001 : ℝ) := by
  have bound : ∀ i, ‖((h.msg t m l r).m i).1‖ ≤ band m := by
    intro i
    simpa [Chassis.msg,hk] using cfg.base (h.summand m l r) i.2
  have e := (cfg.witness hp).quiet (displace_quiet ha hσ bound hs hd hw hb)
  rw [compare]
  rw [loud_eq] at he
  exact (mul_le_mul_of_nonneg_left e (sqrt_nonneg _)).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he hp.pos))

theorem osc {T U : h.Songs p m none} {j : Option c.Osc} {A}
    (hp : Together T U (.inr j) A x d)
    (hb : ‖A.val - 1‖ ≤ tight q x m) :
    dist (((Q.vibe t T).rowVol x (.inr j)).point d)
      (((Q.vibe t U).rowVol x (.inr j)).point d) ≤ d * m.M ^ (-0.001 : ℝ) := by
  cases j with
  | none =>
    exact cfg.mute hp rfl m.detBlur_pos (fun _ => rfl) hb
      (cfg.quiet.tight_le.trans cfg.quiet.loose_le)
      (by unfold detectorError; positivity) cfg.quiet.det cfg.det_error
  | some j =>
    exact cfg.mute hp rfl m.oscBlur_pos (fun _ => rfl)
      (hb.trans cfg.quiet.tight_le) cfg.quiet.loose_le
      (tiny_pos m).le cfg.quiet.osc (cfg.quiet_error ..)

theorem worker {w : m.Worker} {T U : h.Songs p m (some w)} {r} {A}
    (hp : Together T U r A x d)
    (hb : ‖A.val - 1‖ ≤ loose m) :
    dist (((Q.vibe t T).rowVol x r).point d)
      (((Q.vibe t U).rowVol x r).point d) ≤ d * m.M ^ (-0.001 : ℝ) := by
  by_cases ww : w.2 = true
  · exact cfg.mute hp rfl m.finerBlur_pos (fun _ => ite_eq_left ww)
      hb cfg.quiet.loose_le (tiny_pos m).le cfg.quiet.finer (cfg.quiet_error ..)
  · exact cfg.mute hp rfl m.ordinaryBlur_pos (fun _ => ite_eq_right ww)
      hb cfg.quiet.loose_le (tiny_pos m).le cfg.quiet.ord (cfg.quiet_error ..)

end Drive
end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
