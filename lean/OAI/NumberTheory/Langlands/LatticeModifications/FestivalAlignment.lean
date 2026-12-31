module

public import OAI.NumberTheory.Langlands.LatticeModifications.Playlist
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Checking literal MS straightness on the played trajectories

This supplements the finite/recession normalization discussion. Price
time t here = MS time divided by M². Used as an interpretation check;
the pressure analysis can use the direct comparison to the ray
(against which the played trajectory is close by `Recorded`) rather
than compare to a chord of the played trajectory.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology EN Real

variable {X : Type*} [MetricSpace X] [Zero X]

/-- Straightness for every duration. -/
structure Micro.Aligned (m : Micro) (x : ℝ → X) (ε : ℝ) : Prop where
  start : x 0 = 0
  speed (t) (ht : 0 < t) :
    |m.M * dist (x t) 0 / (m.M^2*t) - m.nu| ≤ ε
  tracks (t) (ht : 0 < t) (s) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    m.M * dist (x (s*t)) (interp 0 (x t) s) ≤ ε * (m.M^2 * (s*t))

def Micro.alignError (m : Micro) (k : ℕ) := 2 / (m.M * m.M^k)

private lemma on_chord [CAT0 X] (b : RayBeam X) {s t : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    b.point (s*t) = interp 0 (b.point t) s := by
  rw [← b.start]
  have st : 0 ≤ s*t := mul_nonneg hs ht
  have z : dist (b.point 0) (b.point t) = t * √b.variance := by
    rw [b.dist_eq le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]
  apply eq_interp hs hs'
  · rw [b.dist_eq st le_rfl, sub_zero, abs_of_nonneg st, z, mul_assoc]
  · have d := mul_nonneg (sub_nonneg.mpr hs') ht
    rw [b.dist_eq st ht, show s*t-t = -((1-s)*t) by ring, abs_neg, abs_of_nonneg d, z,
      mul_assoc]

private theorem aligned [CAT0 X] {m : Micro} {x : ℝ → X} {k : ℕ}
    {b : RayBeam X} (hv : b.variance = m.peak ^ 2)
    (h : ∀ t, 0 ≤ t → dist (x t) (b.point t) ≤ t / m.M^k) :
    m.Aligned x (m.alignError k) where
  start := by
    have he := h 0 le_rfl
    rw [b.start, zero_div] at he
    exact dist_eq_zero.mp (le_antisymm he dist_nonneg)
  speed t ht := by
    have speed : m.M * dist (b.point t) 0 / (m.M^2*t) = m.nu := by
      rw [← b.start, b.dist_eq ht.le le_rfl, sub_zero, abs_of_pos ht, hv,
        sqrt_sq m.peak_pos.le, Micro.peak]
      field_simp
    rw [← speed, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos m.M_pos,
      abs_of_pos (by positivity : 0 < m.M^2*t)]
    calc
      _ ≤ m.M * (t / m.M^k) / (m.M^2*t) := by
        gcongr
        exact (abs_dist_sub_le _ _ _).trans (h t ht.le)
      _ = 1 / (m.M * m.M^k) := by field_simp
      _ ≤ m.alignError k := by unfold Micro.alignError; gcongr; norm_num
  tracks t ht s hs hs' := by
    have chord : dist (b.point (s*t)) (interp 0 (x t) s) ≤ s * (t / m.M^k) := by
      rw [on_chord b ht.le hs hs']
      refine (dist_interp_interp_le _ _ _ _ hs hs').trans ?_
      rw [dist_self, mul_zero, zero_add, dist_comm]
      exact mul_le_mul_of_nonneg_left (h t ht.le) hs
    calc
      _ ≤ m.M * ((s*t) / m.M^k + s * (t / m.M^k)) := by
        apply mul_le_mul_of_nonneg_left _ m.M_pos.le
        exact (dist_triangle _ _ _).trans
          (add_le_add (h _ (mul_nonneg hs ht.le)) chord)
      _ = _ := by
        unfold Micro.alignError
        field_simp
        ring

namespace Festival

open CategoryTheory.Langlands

open ArithmeticIntersections Arith

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [HaveSys] [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R]
  [GenericKit.{0}] [VelocityKit.{0}]
  {p : Nat.Primes} [(B.prime p).Central]
  {f : Festival B T R}

/-- Applies simultaneously at each evaluation supplied with an actual seat. -/
theorem Recorded.aligned (h : f.Recorded p) (hf : (f.fleet p).Feedback)
    {Leg : Type} [Fintype Leg] {c : ClockData Leg} (a : Chassis c) (x : Chip) (k : ℕ) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
        [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
        (s : SkySample (B.prime p) C), s.Actual →
      ∀ l (S : a.Songs p m l), S.Clear →
      m.Aligned (fun t => f.sky.eval s.e (f.recorded x S t)) (m.alignError k) := by
  filter_upwards [h a x k, hf a x] with m hm fb
  intro C _ _ _ _ _ _ _ _ s hs l S cl
  have taut : ((f.choir s.e).vibe f.tuner S).Taut x :=
    (fb (f.has_soloist s hs)).taut cl
  exact _root_.OAI.NumberTheory.Langlands.LatticeModifications.aligned taut.voltage (fun t ht => (hm l S cl t ht).error s.e)

end Festival

theorem tendsto_alignError :
    Tendsto (fun m => m.M^2 * m.nu * m.alignError 2)
      (comap Micro.M atTop) (𝓝 0) := by
  have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 30).comp
    (tendsto_log_atTop.comp (tendsto_comap : Tendsto Micro.M (comap Micro.M atTop) atTop))
  have r := t.const_mul (2:ℝ)
  rw [mul_zero] at r
  apply r.congr
  intro m
  simp only [Function.comp_apply, exp_neg, exp_log m.M_pos,
    Micro.nu, Micro.lg, Micro.alignError]
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications
