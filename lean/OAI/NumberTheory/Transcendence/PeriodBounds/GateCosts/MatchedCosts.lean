module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.HolomorphicAction
import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Strip

/-!
# Matched bill

For powers, and then using SVD. Uses PeriodRelations OAI.Analysis.Harmonic.Subharmonic.Strip and MatrixAction.Moment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped BigOperators

open Metric MeasureTheory
variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}
  {S : Safe b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]

lemma center_mul {Q : Type} [Fintype Q] (a : Q → ℝ) (t : ℝ) (i : Q) :
    center (fun j => t * a j) i = t * center a i := by
  rw [center, center, mul_sub, Finset.mul_expect]

lemma sd_mul {Q : Type} [Fintype Q] (a : Q → ℝ) (t : ℝ) :
    sd (fun j => t * a j) = |t| * sd a := by
  simp only [sd, center_mul, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

variable {a : LogField X} {x : S X}

lemma power_zero (a : LogField X) : power a 0 = 1 := by
  funext i
  simp only [power, bend, Pi.zero_apply, zero_mul]
  exact wave_zero

lemma power_one (a : LogField X) :
    power a 1 = bend fun i j => (a i j : ℂ) := by simp [power]

lemma power_add (a : LogField X) (z w) :
    power a (z+w) = power a z * power a w := by
  funext i; simp only [power, bend, Pi.add_apply, Pi.mul_apply, add_mul]
  rw [← wave_add]; rfl

lemma power_scale (a : LogField X) (t : ι → ℝ) (z) :
    power (fun i j => t i * a i j) z = power a (fun i => z i * t i) := by
  simp [power, mul_assoc]

lemma power_scaled (a : LogField X) (t : ℝ) :
    power (fun i j => t * a i j) 1 = power a (fun _ => t) := by
  simpa using power_scale a (fun _ => t) 1

omit [∀ X, MetricSpace (S X)] in
lemma Shields.scale (h : Shields x a) (t : ι → ℝ) : Shields x (fun i j => t i * a i j) :=
  fun z hz => by rw [power_scale]; exact h _ (by simp [hz])

lemma drift_power_one (a : LogField X) (i : ι) :
    drift (power a 1) i = b.t i * sd (a i) := by simp [power_one, drift_bend]

lemma drift_power (a : LogField X) (z) (i : ι) :
    drift (power a z) i = |(z i).re| * drift (power a 1) i := by
  rw [drift_power_one]
  simp [power, drift_bend, sd_mul, mul_left_comm]

lemma tendsto_power (h : Light (power a 1)) (t : ℝ) :
    Tendsto (drift (power a fun _ => t)) b.U (𝓝 (|t| * peak (power a 1))) :=
  (tendsto_const_nhds.mul h.tendsto).congr (fun i => (drift_power a _ i).symm)

lemma light_power (h : Light (power a 1)) (t : ℝ) : Light (power a fun _ => t) :=
  light_of_tendsto (tendsto_power h t)

lemma peak_power (h : Light (power a 1)) (t : ℝ) :
    peak (power a fun _ => t) = |t| * peak (power a 1) := (tendsto_power h t).limUnder_eq

lemma bounded_power (h : Light (power a 1)) {r : ℝ} {z : ι → ℂ} (hr : 0 ≤ r)
    (hz : ∀ᶠ i in b.U, |(z i).re| ≤ r) :
    Light (power a z) ∧ peak (power a z) ≤ r * peak (power a 1) := by
  have hd : ∀ᶠ i in b.U, drift (power a z) i ≤ r * drift (power a 1) i :=
    hz.mono fun i hi => by
      rw [drift_power]
      exact mul_le_mul_of_nonneg_right hi (drift_nonneg ..)
  have l : Light (power a z) := by
    obtain ⟨C,hc⟩ := h
    exact ⟨r*C,(hd.and hc).mono fun _ hi =>
      hi.1.trans (mul_le_mul_of_nonneg_left hi.2 hr)⟩
  exact ⟨l, le_of_tendsto_of_tendsto l.tendsto (tendsto_const_nhds.mul h.tendsto) hd⟩

section strip
variable [∀ X, WSpace (S X)] [Measured S]

lemma Shields.fixed (s : Shields x a) {z : ι → ℂ} (hz : ∀ᶠ i in b.U, (z i).re = 0)
    (f : BoundedSurj (power a z)) : run (glide (power a z)) x = x := by
  let p i := z i - (z i).re
  have pure : ∀ i, (p i).re = 0 := by simp [p]
  have m : BoundedSurj (power a p) :=
    floats_uni fun i => Uni.wave (by simp [pure])
  refine (run_congr ?_ x).trans (s p pure)
  exact hz.mono fun i hi => by rw [f.mat, m.mat]; simp [power,bend,p,hi]

local notation "D" => closedBall (0 : ℂ) 1
local notation "O" => ball (0 : ℂ) 1

open scoped Matrix.Norms.L2Operator in
lemma phase_power (a : LogField X) (i : ι) {f : ℂ → ℂ} (fc : ContinuousOn f D)
    (fa : AnalyticOnNhd ℂ f O) :
    ∃ k : ℂ → Circle,
      let g z := (k z : ℂ) • level (power a (fun _ => f z) i)
      ContinuousOn g D ∧ AnalyticOnNhd ℂ g O := by
  -- normalize identity family on large ball containing range f; compose
  obtain ⟨r,hr⟩ := (isCompact_closedBall _ _).image_of_continuousOn fc |>.isBounded |>.subset_ball 0
  have hm : Set.MapsTo f D (ball 0 r) := fun z hz => hr ⟨z,hz,rfl⟩
  have ha : AnalyticOnNhd ℂ (fun z => (power a (fun _ => z) i).val) (ball 0 r) := by
    intro z _
    apply Leakage.analyticAt_l2.mpr
    intro j k
    simp only [power, bend, wave_val, Matrix.diagonal_apply]
    split_ifs
    · exact (analyticAt_id.mul analyticAt_const).cexp
    · exact analyticAt_const
  obtain ⟨k,hk⟩ := phase_normalizer ha
  exact ⟨k ∘ f, hk.continuousOn.comp fc hm, hk.comp fa (hm.mono_left ball_subset_closedBall)⟩

variable [IsometricGates S] [Nice S]

lemma strip (s : Shields x a) (l : Light (power a 1)) (o : S X)
    (ho : ∀ p, Light (bend p) → fare o (bend p) ≤ peak (bend p))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    fare x (power a fun _ => t) ≤ (peak (power a 1) + 2 * dist x o) * t := by
  let C := peak (power a 1) + 2 * dist x o
  have pos : 0 ≤ C := add_nonneg l.peak_nonneg (by positivity)
  have lim : Tendsto (fun ε => C * (t + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (C*t)) := by
    simpa using (show Continuous (fun ε => C * (t + ε)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨f,fc,fa,f0,fb,δ,δb,δe⟩ := exists_strip ht (show 0 < ε from he)
  have cont := Complex.continuous_re.comp_continuousOn fc
  have cont' : Continuous (fun z : Circle => (f z).re) :=
    cont.comp_continuous continuous_subtype_val circle_closed
  have avg : ∫ z : Circle, (f z).re ∂OAI.Analysis.Harmonic.circleMeasure = t := by
    rw [← OAI.Analysis.Harmonic.avg_eq_integral_one (fun z => (f z).re), InnerProductSpace.HarmonicContOnCl.circleAverage_eq, f0,
      Complex.ofReal_re]
    rw [abs_one]
    refine ⟨fun z hz => (fa z hz).harmonicAt_re, cont.mono ?_⟩
    exact closure_ball_subset_closedBall
  let g z := power a fun _ => f z
  let d (p : Circle) := (f p).re + δ p
  have dc : Continuous d := cont'.add δ.continuous
  let c : C(Circle, ℝ) := ⟨_, continuous_const (y := C) |>.mul dc⟩
  have price (z : ι → ℂ) (hz : ∀ i, z i ∈ D) :
      BoundedSurj (probe g z) ∧ fare x (probe g z) ≤ C := by
    obtain ⟨hl,hb⟩ := bounded_power l (z := f ∘ z) zero_le_one (.of_forall fun i =>
      (abs_of_nonneg (fb _ (hz i)).1).trans_le (fb _ (hz i)).2)
    rw [one_mul] at hb
    exact ⟨hl.floats, (fare_le x o _).trans (add_le_add_left ((ho _ hl).trans hb) _)⟩
  have center : fare x (power a fun _ => t) =
      dist (run (glide (g 0)) (wCenter (ContinuousMap.const _ x))) (wCenter (ContinuousMap.const _ x)) := by
    simp only [fare, g, f0, wCenter_const]
  rw [center]
  refine (phase_major g (.of_forall fun i => phase_power a i fc fa) (fun z hz => (price z hz).1)
    _ _ c ?_).trans ?_
  · intro z p hp
    obtain ⟨hf,hp'⟩ := price (fun i => z i) (fun _ => circle_closed _)
    rcases lt_or_ge (d p) 1 with h|h
    · have pure : ∀ᶠ i in b.U, (f (z i)).re = 0 := by
        filter_upwards [(dc.continuousAt.tendsto.comp hp).eventually_lt_const h] with i hi
        change (f (z i)).re + δ (z i) < 1 at hi
        rcases δb (z i) with ⟨⟨hn,_⟩,hi'|hi'|hi'⟩
        · exact hi'
        · linarith
        · linarith [(fb _ (circle_closed (z i))).1]
      change dist (run (glide (power a fun i => f (z i))) x) x ≤ _
      rw [s.fixed pure hf, dist_self]
      exact mul_nonneg pos (add_nonneg (fb _ (circle_closed p)).1 (δb p).1.1)
    · exact hp'.trans (le_mul_of_one_le_right pos h)
  · change ∫ z, C * ((f z).re + δ z) ∂OAI.Analysis.Harmonic.circleMeasure ≤ _
    rw [integral_const_mul, integral_add (loop_integrable cont') (loop_integrable δ.continuous), avg]
    exact mul_le_mul_of_nonneg_left (by linarith) pos

lemma Shields.fare_le [Calibrated S] (s : Shields x a) (l : Light (power a 1)) :
    fare x (power a 1) ≤ peak (power a 1) := by
  obtain ⟨o,ho⟩ := Calibrated.point (S := S) X
  let Dst := 2 * dist x o
  let p := peak (power a 1)
  have lim : Tendsto (fun r : ℝ => p + Dst * r⁻¹) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add (tendsto_const_nhds.mul
      (a := Dst) tendsto_inv_atTop_zero)
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 1] with r hr
  have pos : 0 < r := zero_lt_one.trans_le hr
  have t := strip (s.scale fun _ => r)
    (by rw [power_scaled]; exact light_power l r) o (fun w hw => (ho w hw).1)
    (show r⁻¹ ∈ Set.Icc 0 1 from ⟨by positivity, inv_le_one_of_one_le₀ hr⟩)
  rw [power_scaled, peak_power l, abs_of_pos pos, power_scale] at t
  have eq : (fun _ : ι => (r⁻¹ : ℝ) * (r : ℂ)) = 1 := by ext; simp [pos.ne']
  rw [eq] at t
  refine t.trans_eq ?_
  unfold Dst p
  field_simp

end strip

lemma BoundedFourthMoment.scale (h : BoundedFourthMoment a) (t : ℝ) : BoundedFourthMoment (fun i j => t * a i j) := by
  obtain ⟨C,h⟩ := h
  refine ⟨t^4 * C,h.mono fun i hi => ?_⟩
  simpa only [center_mul, mul_left_comm (b.t i) t, mul_pow, ← Finset.mul_expect]
    using mul_le_mul_of_nonneg_left hi (show 0 ≤ t^4 by positivity)

section exact

variable [IsometricGates S] [Calibrated S]

lemma peak_le_fare (l : Light (power a 1)) (h : BoundedFourthMoment a) (x : S X) :
    peak (power a 1) ≤ fare x (power a 1) := by
  obtain ⟨o,ho⟩ := Calibrated.point (S := S) X
  have lower (r : ℝ) (hr : 0 ≤ r) :
      r * peak (power a 1) ≤ fare x (power a fun _ => r) + 2 * dist o x := by
    refine le_trans ?_ (fare_le o x _)
    have e := (ho _ (light_power l r)).2 (by simpa using h.scale r)
    change fare o (power a _) = peak (power a _) at e
    rw [e,peak_power l,abs_of_nonneg hr]
  have upper (n : ℕ) :
      fare x (power a fun _ => (n : ℝ)) ≤ n * fare x (power a 1) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      simp only [Complex.ofReal_zero]
      rw [show (fun _ : ι => (0:ℂ)) = 0 from rfl, power_zero, fare_one, zero_mul]
    | succ n ih =>
      have f : (fun _ : ι => ((n+1 : ℕ) : ℝ) : ι → ℂ) =
          (fun _ => ((n : ℝ) : ℂ)) + 1 := by ext; simp
      rw [f,power_add,Nat.cast_succ,add_mul,one_mul]
      exact ((light_power l n).floats.fare_mul l.floats x).trans (add_le_add_left ih _)
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * dist o x / (peak (power a 1) - fare x (power a 1)))
  linarith [(div_lt_iff₀ (sub_pos.mpr bad)).mp hn, lower n (by positivity), upper n]

variable [Nice S] [∀ X, WSpace (S X)] [Measured S]

lemma Shields.fare_eq (s : Shields x a) (l : Light (power a 1)) (h : BoundedFourthMoment a) :
    fare x (power a 1) = peak (power a 1) :=
  le_antisymm (s.fare_le l) (peak_le_fare l h x)

lemma Shields.line (s : Shields x a) (l : Light (power a 1)) (h : BoundedFourthMoment a) (r t : ℝ) :
    dist (run (glide (power a fun _ => r)) x) (run (glide (power a fun _ => t)) x) =
      |t-r| * peak (power a 1) := by
  have e : power a (fun _ => r) * power a (fun _ => ((t-r : ℝ) : ℂ)) =
      power a (fun _ => t) := by
    rw [← power_add]
    exact congrArg _ (funext fun _ => by simp)
  have h' := (s.scale fun _ => t-r).fare_eq
    (by rw [power_scaled]; exact light_power l _) (h.scale _)
  rw [power_scaled, peak_power l] at h'
  rw [← turnstile (light_power l r).floats (light_power l t).floats,
    ← e, inv_mul_cancel_left, h']

end exact

section svd
variable [IsometricGates S] [Calibrated S] [Nice S] [∀ X, WSpace (S X)] [Measured S]

lemma fare_matched {g u v : Tube X} (hu : ∀ i, Uni (u i)) (hv : ∀ i, Uni (v i))
    (e : g = u * power a 1 * v) (l : Light g)
    (fx : run (glide u) x = x) (fy : run (glide v) x = x) (s : Shields x a) :
    fare x g ≤ peak g ∧ (BoundedFourthMoment a → fare x g = peak g) := by
  have hd : drift g = drift (power a 1) := by
    funext i
    rw [drift_power_one, drift, sd_pitch_real (hu i) (hv i)
      (show g i = u i * wave (fun j => (a i j : ℂ)) * v i by rw [e,power_one]; rfl)]
  have la : Light (power a 1) := by rwa [Light, ← hd]
  have hp : peak g = peak (power a 1) := by rw [peak, hd, peak]
  have hf : fare x g = fare x (power a 1) := by
    rw [e, fare, ((floats_uni hu).mul la.floats).run_mul (floats_uni hv), fy,
      (floats_uni hu).run_mul la.floats, fare,
      ← dist_run (glide u) (run (glide (power a 1)) x) x, fx]
  rw [hp,hf]
  exact ⟨s.fare_le la, s.fare_eq la⟩

end svd

section page
variable (F : ThermalInput) (n : ℕ)
  {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

lemma drift_wind_raw_step (charge : F.b.t = F.b.step) (g : F.ι → ComplexGL Q) (i : F.ι) :
    drift (wind F n g) i = √(2 ^ n) * sd (pitch (g i)) := by
  rw [drift_wind, charge, step_len]

lemma peak_wind (charge : F.b.t = F.b.step) (g : ComplexGL Q) :
    peak (wind F n fun _ => g) = √(2 ^ n) * sd (pitch g) :=
  (tendsto_const_nhds.congr (fun i => (drift_wind_raw_step F n charge (fun _ => g) i).symm)).limUnder_eq

def layer (d : Q → ℝ) : LogField (F.page n Q) :=
  fun _ x => ∑ j, d (x j)

lemma layer_power (d : Q → ℝ) (z) :
    power (layer F n d) z = wind F n (fun i => wave (fun j => z i * d j)) := by
  funext i
  rw [power, bend, wind_apply, spread_wave]
  simp [layer, Finset.mul_sum]

lemma layer_one (d : Q → ℝ) :
    power (layer F n d) 1 = wind F n (fun _ => wave (fun j => d j)) := by
  simp [layer_power]

omit [DecidableEq Q] in
lemma layer_fourth (charge : F.b.t = F.b.step) (d : Q → ℝ) : BoundedFourthMoment (layer F n d) := by
  let p := 𝔼 x, center d x ^ 4
  let q := (𝔼 x, center d x ^ 2)^2
  refine ⟨(2^n)^2 * (p + 3*q), .of_forall fun i => ?_⟩
  unfold layer
  rw [page_moment F n d i (fun x => (F.b.t i * x)^4)]
  simp only [mul_pow, ← Finset.mul_expect, charge]
  rw [MatrixAction.Replicas.fourth (center_mean d)]
  have hn : 1 ≤ (pageLen F.B n i : ℝ) := by
    have := F.b_pos i
    exact_mod_cast (show 0 < pageLen F.B n i by unfold pageLen; positivity)
  have he : (2:ℝ)^n = F.b.step i ^ 2 * (pageLen F.B n i : ℝ) := by
    rw [← Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^n), ← step_len F n i, mul_pow,
      Real.sq_sqrt (zero_le_one.trans hn)]
  rw [he,mul_pow,← pow_mul,show 2*2=4 from rfl,mul_assoc (F.b.step i ^ 4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : 0 ≤ p := Finset.expect_nonneg fun _ _ => by positivity
  change _ * p + _ * q ≤ _
  nlinarith [mul_nonneg (show 0 ≤ (pageLen F.B n i : ℝ)^2 - pageLen F.B n i by nlinarith) hp,
    mul_nonneg (zero_le_one.trans hn) (show 0 ≤ q from sq_nonneg _)]

lemma layer_light (d : Q → ℝ) : Light (power (layer F n d) 1) := by
  classical
  rw [layer_one]
  exact light_wind F n _ ⟨_, .of_forall fun _ => le_rfl⟩

lemma layer_peak (charge : F.b.t = F.b.step) (d : Q → ℝ) :
    peak (power (layer F n d) 1) = √(2 ^ n) * sd d := by
  rw [layer_one, peak_wind F n charge, sd_pitch_wave]
  simp

variable {F n} {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]
  [IsometricGates S] [Nice S] [Calibrated S] [∀ X, WSpace (S X)] [Measured S]

lemma layer_fare (charge : F.b.t = F.b.step)
    (d : Q → ℝ) (x : S (F.page n Q)) (h : Shields x (layer F n d)) :
    dist (run (ride F n (wave (fun j => d j))) x) x = √(2 ^ n) * sd d := by
  rw [ride, ← layer_one, ← fare, h.fare_eq (layer_light ..) (layer_fourth F n charge d),
    layer_peak F n charge]

lemma layer_line (charge : F.b.t = F.b.step)
    (d : Q → ℝ) (x : S (F.page n Q)) (h : Shields x (layer F n d)) (r t : ℝ) :
    dist (run (ride F n (wave (fun j => (r : ℂ) * d j))) x)
      (run (ride F n (wave (fun j => (t : ℂ) * d j))) x) =
        |t-r| * (√(2 ^ n) * sd d) := by
  have eq := h.line (layer_light ..) (layer_fourth F n charge d) r t
  rw [layer_peak F n charge, layer_power, layer_power] at eq
  exact eq

lemma layer_plane (charge : F.b.t = F.b.step)
    (d e : Q → ℝ) (x : S (F.page n Q)) (h : Shields x (layer F n (d-e))) :
    dist (run (ride F n (wave (fun j => d j))) x)
      (run (ride F n (wave (fun j => e j))) x) =
        √(2 ^ n) * sd (d-e) := by
  rw [← show wave (fun j => e j) * wave (fun j => (d-e) j) =
        wave (fun j => d j) by rw [← wave_add]; congr 1; ext; simp,
    ride_mul, run_seq, dist_run]
  exact layer_fare charge _ x h

end page

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
