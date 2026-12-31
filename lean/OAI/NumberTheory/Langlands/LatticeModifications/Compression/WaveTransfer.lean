module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LevelTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wave
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Wave estimates

* `Levels.state`: metric comparison of thermals for a change of box,
  including smoothing, via quadratic barriers.
* `Box.drift_W`: moving by a drift controlled by the message.
* `W` versus `Z`.

Supports (the grid resolution condition for smoothing) is used here to get
the correct physical step in comparisons, not needed for diameter bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Lab Controller
open FinLaw (unif)

namespace Scale
variable (s : Scale)

/-- Normalized step 1/q = dη. -/
def beat := (s.q.val : ℝ)⁻¹

/-- Smoothing radius. -/
def radius := (s.d.val : ℝ)⁻¹

lemma beat_pos : 0 < s.beat := by unfold beat; positivity
lemma radius_pos : 0 < s.radius := by unfold radius; positivity

lemma beat_sq : s.beat ^ 2 = s.α := by simp [beat, α, inv_pow]
lemma beat_le : s.beat ≤ 1 := by nlinarith [s.beat_sq, s.α_le]
lemma radius_le : s.radius ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast s.d.pos)

lemma radius_beat : s.radius * s.beat = s.η := by
  rw [radius, beat, η, one_div, mul_inv]


lemma beat_eq : s.d.val * s.η = s.beat := by
  rw [← s.radius_beat, ← mul_assoc, radius, mul_inv_cancel₀ (by positivity), one_mul]

lemma span (j : ℤ) : s.step j = s.radius * (s.beat * j) := by
  rw [step, ← mul_assoc, radius_beat]

end Scale

variable {ι : Type} [Fintype ι] {b b' : Box ι} {M : Lab finiteKit}
  {u : Option (Smooth ι M)}
variable {H : Geo finiteKit} {w ε T : ℝ}

lemma Cell.at_step (c : Cell) (s : Scale)
    (h : s.d.val * s.q.val ∣ c.depth.val) :
    c.At (c.step s) s.η := by
  let n := c.depth.val / (s.d.val * s.q.val)
  have hn := Nat.div_mul_cancel h
  have hc := c.point_congr_nat 1 n
  have hi : n * c.mesh 1 = s.η := by
    rw [mesh, Scale.η]
    field_simp
    rw [mul_assoc]
    exact_mod_cast hn
  rw [hi, c.side_one] at hc
  exact (Cong.of_mem hc).symm

/-- Optional step in blur units. -/
def pace (u : Option (Smooth ι M)) (j : ℤ) (m : M) (i : ι) :=
  match u with
  | none => (0:ℝ)
  | some s => s.offset (fun _ => 1) j m i

omit [Fintype ι] in
lemma pace_le (u : Option (Smooth ι M)) (j : ℤ) (m : M) (i : ι) :
    |pace u j m i| ≤ |(timing u).step j| := by
  cases u
  · simp [pace]
  · simp only [pace, timing, Smooth.offset, mul_one, Smooth.sign]
    split_ifs <;> simp


omit [Fintype ι] in
lemma at_pace (hb : b.Supports u) (j : ℤ) (m : M) (i : ι) :
    (b i).At (j • b.kick u m i) (pace u j m i) := by
  cases u with
  | none =>
    simpa [Box.kick, pace] using (b i).at_zero
  | some s =>
    simp only [Box.kick, Box.step, pace, Smooth.offset, mul_one]
    split_ifs with hi
    · subst i
      have h := (((b s.axis).at_step _ (hb s rfl)).zsmul (s.sign m)).zsmul j
      rwa [Scale.step, ← mul_assoc, mul_comm _ (j:ℝ)]
    · simpa using (b i).at_zero

lemma Box.wind_drift (b : Box ι) (u : Option (Smooth ι M)) (j : ℤ) :
    b.wind u j = drift b.noise (fun m => j • b.kick u m) :=
  Gate.ext fun _ => b.wind_apply ..

section Comparison
variable {I : Type*} [MetricSpace I] [CAT0 I]
  {w₁ w₂ z₁ z₂ : ℤ → I} {s : Scale} {c r : ℝ}


private lemma wave_bound
    (h : Diffused s.α z₁ w₁) (k : Diffused s.α z₂ w₂)
    (hc : 0 ≤ c) (hr : 0 ≤ r)
    (est : ∀ j, dist (z₁ j) (z₂ j) ≤ (r * (2 + |s.beat * j|)) ^ (1 / 3:ℝ) * c)
    (j : ℤ) (hj : |s.beat * j| ≤ 1) :
    dist (w₁ j) (w₂ j) ≤ 5 * r ^ (1 / 3:ℝ) * c := by
  let z := r ^ (1 / 3:ℝ) * c
  have hz : 0 ≤ z := by unfold z; positivity
  have env n : s.α * (n:ℝ) ^ 2 = |s.beat * n| ^ 2 := by rw [sq_abs, mul_pow, s.beat_sq]
  refine (h.barrier k (3 * z) z hz (fun i => ?_) j).trans ?_
  · refine (est i).trans ?_
    rw [Real.mul_rpow hr (by positivity), mul_assoc z, env]
    rw [mul_comm (r ^ _ : ℝ), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (le_trans (Real.rpow_le_self_of_one_le
        (by linarith [abs_nonneg (s.beat * i)]) (by norm_num))
        (show _ ≤ 3 + |s.beat * i| ^ 2 by nlinarith))
      hz) ?_
    change (3 + _) * z ≤ _; exact le_of_eq (by ring)
  · rw [mul_assoc z, env]
    have sq : |s.beat * j| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hj
    rw [mul_assoc 5]
    linear_combination z * sq
end Comparison


variable [ReadingComparisonResults]

lemma Levels.wave {c : Levels b b'} (g : Good H w)
    (ht : 0 ≤ T) (hp : 0 ≤ ε) (hle : ε ≤ 1) (fine : c.IsFine ε)
    (hb : b.Supports u) (hb' : b'.Supports u)
    (j : ℤ) (hj : |(timing u).beat * j| ≤ 1) :
    dist (b'.W H u T j) ((c.pad H T M).app (b.W H u T j)) ≤
      640 * dimCost ι * ε ^ (1 / 3 : ℝ) * T * √w := by
  unfold dimCost
  refine (wave_bound (b'.diffused ..)
    ((b.diffused ..).map (c.pad H T M).isometry)
    (by positivity : 0 ≤ 128 * (Nat.card ι + 1) * T * √w) hp
    (fun i => ?_) j hj).trans (le_of_eq (by ring))
  rw [Box.Z, Box.Z, Box.wind_drift, Box.wind_drift]
  let R := 2 + |(timing u).beat * i|
  have hR : 2 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  refine (Levels.transfer g ht fine hp hle hR _ _ ?_).trans (le_of_eq (by unfold R; ring))
  intro m k
  refine ⟨pace u i m k, ?_, at_pace hb i m k, at_pace hb' i m k⟩
  rw [add_comm]
  apply add_le_add le_rfl
  refine (pace_le ..).trans ?_
  rw [Scale.span, abs_mul, abs_of_pos (timing u).radius_pos]
  exact mul_le_of_le_one_left (abs_nonneg _) (timing u).radius_le


lemma Levels.state {c : Levels b b'} (g : Good H w)
    (ht : 0 ≤ T) (hp : 0 ≤ ε) (hle : ε ≤ 1) (fine : c.IsFine ε)
    (hb : b.Supports u) (hb' : b'.Supports u) :
    dist (b'.state H u T) ((c.pad H T M).app (b.state H u T)) ≤
      640 * dimCost ι * ε ^ (1 / 3 : ℝ) * T * √w := by
  simpa using Levels.wave g ht hp hle fine hb hb' 0 (by simp)

lemma Box.raw_near (g : Compression.Good H w) (ht : 0 ≤ T) (hb : b.Supports u) (j : ℤ) :
    dist (b.W H u T j) (b.Z H u T j) ≤
      640 * dimCost ι * (timing u).radius ^ (1 / 3 : ℝ) * T * √w := by
  rw [W, Z, dist_push, ← W_zero]
  unfold dimCost
  refine (wave_bound (b.diffused ..)
    (diffused_const (Scale.α_pos _) (Scale.α_le _) (b.thermal H T ⊗ₑ 0))
    (by positivity : 0 ≤ 128 * (Nat.card ι + 1) * T * √w)
    (timing u).radius_pos.le (fun i => ?_) 0 (by simp)).trans (le_of_eq (by ring))
  rw [Z, wind_drift]
  let r := (timing u).radius * (2 + |(timing u).beat * i|)
  have hr : 0 ≤ r := mul_nonneg (Scale.radius_pos _).le (by positivity)

  refine (Box.drift_le g ht (lowAll_zero _ _) _ hr ?_).trans (le_of_eq (by unfold r; ring))
  intro k
  refine ⟨fun m => pace u i m k, fun m => at_pace hb i m k,
    FinLaw.expect_le _ fun m _ => (pace_le ..).trans ?_⟩
  rw [Scale.span, abs_mul, abs_of_pos (timing u).radius_pos]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (Scale.radius_pos _).le

lemma Box.drift_W (g : Compression.Good H w) (ht : 0 ≤ T)
    (s : M → b.Noise) {h : ℝ} (hh : 0 ≤ h)
    (cost : ∀ i, ∃ d : M → ℝ, (∀ m, (b i).At (s m i) (d m)) ∧
      (unif M).expect (fun m => |d m|) ≤ h)
    (j : ℤ) :
    displacement (drift b.noise s) (b.W H u T j) ≤
      128 * dimCost ι * h ^ (1 / 3:ℝ) * T * √w := by
  have df := b.diffused H u T
  refine (df.map (isometry_push _)).dist_le df (fun i => ?_) j
  have commute : (b.wind u i).trans (drift b.noise s) =
      (drift b.noise s).trans (b.wind u i) := by
    rw [wind_drift]
    exact Gate.ext fun _ => Prod.ext (add_right_comm ..) rfl
  rw [Z, ← push_trans, commute, push_trans, dist_push]
  exact Box.drift_le g ht (lowAll_zero _ _) s hh cost


namespace Box

private lemma Z_radius (g : Compression.Good H w) (ht : 0 ≤ T) (j : ℤ) :
    dist (b.Z H u T j) (b.thermal H T ⊗ₑ 0) ≤ 4 * T * √w := by
  let := g.split
  let := g.control
  have cap := b.caps_thermal (H:=H) ht
  let δ (x : b.noise.lab.prod M) := j • b.kick u x.2
  have low := cap.lowAll.tens (lowAll_zero _ M)
  refine (g.change ht low (cap.high.onFst _) _ δ (fun x => b.wind_apply ..)).trans ?_
  suffices he : (unif _).entropy δ ≤ 1 from
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (Real.sqrt_le_one.mpr he)) ht)
        (Real.sqrt_nonneg _)
  unfold δ
  cases u with
  | none => simp [kick]
  | some s =>
    refine (ent_le _ (y := fun x => s.bit x.2) ?_).trans
      ((FinLaw.entropy_le_log_card _ _).trans ?_)
    · intro a b e
      funext i
      simp only [kick, Pi.smul_apply, step, Smooth.sign, e]
    · have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      norm_num [Nat.card_eq_fintype_card] at hb ⊢
      exact hb


lemma Z_diam (g : Compression.Good H w) (ht : 0 ≤ T) (i j : ℤ) :
    dist (b.Z H u T i) (b.Z H u T j) ≤ 4 * T * √w := by
  rw [← dist_push (b.wind u (-j)), push_Z, push_Z, add_neg_cancel, Z_zero]
  exact Z_radius g ht _

lemma W_vs_Z (g : Compression.Good H w) (ht : 0 ≤ T) (i j : ℤ) :
    dist (b.W H u T i) (b.Z H u T j) ≤ 4 * T * √w :=
  (b.diffused ..).dist_le
    (diffused_const (Scale.α_pos _) (Scale.α_le _) _)
    (fun _ => Z_diam g ht _ _) i

lemma W_diam (g : Compression.Good H w) (ht : 0 ≤ T) (i j : ℤ) :
    dist (b.W H u T i) (b.W H u T j) ≤ 4 * T * √w :=
  (b.diffused ..).dist_le
    (diffused_const (Scale.α_pos _) (Scale.α_le _) _)
    (fun _ => (dist_comm ..).trans_le (W_vs_Z g ht _ _)) i

end Box

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
