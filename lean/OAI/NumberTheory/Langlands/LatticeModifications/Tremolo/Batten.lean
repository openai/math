module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Direction jitter from row errors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tremolo


open Real _root_.Filter EN Compression
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c} {D : Vox R p C}
  {m : Micro} {l : m.Leaf} {x : Chip} {S T : h.Songs p m l}

/-- Row error condition on the unstraightened shell. -/
def Level (D : Vox R p C) (S T : h.Songs p m l) : Prop :=
  ∀ r, let z := h.msg D.tuner m l r
    ∀ t, 0 ≤ t →
      dist (played (D.choir.model 1) z (S r).Λ (S r).M t)
        (played (D.choir.model 1) z (T r).Λ (T r).M t) ≤ m.soot*t

lemma levelStraight (air : D.OnAir h x m) (hs : S.Clear) (ht : T.Clear) (hL : Level D S T)
    (r) (t : ℝ) (h0 : 0 ≤ t) :
    dist (((D.vibe S).row r).point t) (((D.vibe T).row r).point t) ≤ 11*m.soot*t := by
  let z := h.msg D.tuner m l r
  let b := (m.hum (R := R) (G := D.geo) (h.Axis m l r)).point t 1
  let n (s : h.Songs p m l) := (D.choir.sing m z (s r)).point t 1
  let u (s : h.Songs p m l) := played (D.choir.model 1) z (s r).Λ (s r).M t
  have error {s : h.Songs p m l} (ok : s.Clear) : dist (n s) (u s) ≤ 5*m.soot*t := by
    have := (air.inTune l r (s r) (ok r).1 (ok r).2).error 1 h0
    change _ ≤ _ * √1 at this
    rw [sqrt_one,mul_one] at this
    exact this
  change dist (n S ⊗ₑ b) (n T ⊗ₑ b) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_tens_sq, dist_self, zero_pow (by decide), add_zero]
  apply pow_le_pow_left₀ dist_nonneg
  calc
    _ ≤ dist (n S) (u S) + dist (u S) (u T) + dist (n T) (u T) := by
      rw [dist_comm (n T)]
      exact (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ ≤ 5*m.soot*t + m.soot*t + 5*m.soot*t :=
      add_le_add (add_le_add (error hs) (hL r t h0)) (error ht)
    _ = _ := by ring

lemma levelAmp (air : D.OnAir h x m) (hs : S.Clear) (ht : T.Clear) (hL : Level D S T)
    (t : ℝ) (h0 : 0 ≤ t) :
    dist (((D.vibe S).voltage x).point t) (((D.vibe T).voltage x).point t) ≤
      11*m.soot*t*m.peak := by
  have cal := air.caliber hs ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [Vibe.voltage_dist_sq cal.same, mul_pow (11*m.soot*t)]
  calc
    _ ≤ (11*m.soot*t)^2 * ∑ r, ((D.vibe S).rowVol x r).variance := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      have rv := (one_le_pow₀ m.lg_gt.le).trans (air.var S r (hs r).1 (hs r).2).1
      have p := levelStraight air hs ht hL r (x.leafAmp m l*(m.M^2*t)) (by positivity)
      have rr := (h.rate x m l r).prop.le
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg p 2) rr).trans
      change _ ≤ _ * ((m.M^2)^2 * (_^2 * (_ * ((D.vibe S).row r).variance)))
      apply (le_mul_of_one_le_right (mul_nonneg rr (sq_nonneg _)) rv).trans
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (cal.small.trans (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ m.lg_gt.le)))
      (sq_nonneg _)

omit [GenericKit.{0}] in
private lemma small (big : exp 150 ≤ m.M) :
    11*m.soot*m.peak ≤ 1 / m.peak^3 := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← Real.log_le_log_iff (by positivity) one_pos,
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), Micro.soot, log_exp, Micro.peak,
    log_mul (by positivity) (by positivity), Micro.nu, log_pow, log_one]
  have hb : 150 ≤ m.lg := (Real.le_log_iff_exp_le m.M_pos).mpr big
  have hg := Real.log_le_sub_one_of_pos m.lg_pos
  unfold Micro.lg at *
  push_cast
  nlinarith [sq_nonneg (log m.M - 150), Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11)]

lemma batten (big : exp 150 ≤ m.M) (air : D.OnAir h x m) (hs : S.Clear) (ht : T.Clear)
    (hL : Level D S T) :
    dist ((D.vibe S).voltage x).dir ((D.vibe T).voltage x).dir ≤ 1 / m.peak^3 := by
  apply le_of_tendsto (Tits.tendsto_ratio _ _ 0 0)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  rw [RayBeam.dir_ray _ h.le, RayBeam.dir_ray _ h.le, div_le_iff₀ h]
  apply (levelAmp air hs ht hL t h.le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (small big) h.le

end OAI.NumberTheory.Langlands.LatticeModifications.Tremolo
