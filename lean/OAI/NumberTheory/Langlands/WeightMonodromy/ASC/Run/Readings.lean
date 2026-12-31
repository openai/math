module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Panels
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Depth and sensor reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {S : Static} {A B C : Alphabet}
  {f : Port A C} {g : Port B C}

/-- Sensor relative depth as function of passive reading x. -/
def frac (r t x : ℝ) : ℝ :=
  max 0 (min (r⁻¹ * (max (-r) (min x r) + r/2 + -t)) 1)

/-- Sensor depth corresponding to a threshold. -/
def reading (r t : ℝ) (X : S.Flag A) : S.Flag A :=
  depth r t ((trim r X).addConst (r/2))

theorem reading_range (r t) (X : S.Flag A) :
    (reading r t X).InRange 0 1 := depth_range ..

theorem frac_mono {r} (hr : 0 ≤ r) (t) : Monotone (frac r t) := by
  intro x y hxy
  unfold frac
  gcongr

theorem frac_range (r t x) : frac r t x ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

variable {r : ℝ}

private theorem frac_lip' (hr : 0 ≤ r) (t x y) :
    |frac r t x - frac r t y| ≤ r⁻¹ * |x-y| := by
  have h (a b c d : ℝ) :
      |max c (min a d) - max c (min b d)| ≤ |a - b| := by
    rw [max_comm, max_comm c]
    apply (abs_max_sub_max_le_abs ..).trans
    apply (abs_min_sub_min_le_max ..).trans
    simp
  apply (h _ _ 0 1).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r⁻¹),
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact mul_le_mul_of_nonneg_left (h ..) (by positivity)

theorem frac_lip (hr : 0 < r) (t) :
    LipschitzWith 1 (fun x => r * frac r t x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (frac_lip' hr.le t x y) hr.le).trans
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', NNReal.coe_one]

variable (t : ℝ)

private theorem reading_grid (hr : 0 ≤ r) (X : S.Flag A) :
    X.grid.Realizes (reading r t X) (frac r t) := by
  have c := X.grid.realizes_constant
  have h := ((c (-r)).sup (X.realizes.inf (c r))).addConst (r/2)
  exact (c 0).sup (((h.addConst (-t)).scale (inv_nonneg.mpr hr)).inf (c 1))

theorem reading_map (hr : 0 ≤ r) (X : S.Flag A) :
    (reading r t X).toScore = X.map (frac r t) (frac_mono hr t) := by
  have h := X.realizes.map _ (frac_mono hr t)
  exact ((reading_grid t hr X).eq_iff h).mpr (.of_forall fun _ => rfl)

theorem reading_dist (hr : 0 ≤ r) (X Y : S.Flag A) :
    dist (reading r t X) (reading r t Y) ≤ dist X Y / r := by
  change Score.d2 _ _ ≤ _
  rw [reading_map t hr, reading_map t hr, div_eq_inv_mul]
  exact Score.d2_map_le X.l2 Y.l2 _ (K := ⟨r⁻¹, by positivity⟩)
    (.of_dist_le_mul (frac_lip' hr t))

theorem reading_mean (hr : 0 ≤ r) {X : S.Flag A} {Y : S.Flag B}
    (h : X.law = Y.law) :
    (reading r t X).mean = (reading r t Y).mean := by
  rw [(reading_grid t hr X).mean, (reading_grid t hr Y).mean, Score.law_grid, Score.law_grid, h]

theorem depth_mean (hr : 0 ≤ r) {X : S.Flag A} {Y : S.Flag A}
    (h : X.law = Y.law) :
    (depth r t X).mean = (depth r t Y).mean := by
  have e (Z : S.Flag A) :
      Z.grid.Realizes (depth r t Z) (fun x => max 0 (min (r⁻¹ * (x + -t)) 1)) := by
    have c := Z.grid.realizes_constant
    exact (c 0).sup (((Z.realizes.addConst (-t)).scale (inv_nonneg.mpr hr)).inf (c 1))
  rw [(e X).mean, (e Y).mean, Score.law_grid, Score.law_grid, h]

theorem run_depth (p : Port A C) (r) (X : S.Flag A) :
    S.run p (depth r t X) = depth r t (S.run p X) := by simp [depth]

theorem run_reading (p : Port A C) (r) (X : S.Flag A) :
    S.run p (reading r t X) = reading r t (S.run p X) := by
  simp [reading, run_depth, run_trim]

/-- Pairing dynamic with static on apart ports. -/
theorem pair_ports (h : f.Apart g) (X : Screen S) (U : X.Flag A) (V : S.Flag B) :
    (X.run f U).pair (X.play (S.run g V)) = U.mean * V.mean := by
  rw [X.play_run]
  exact (X.registers h).pair_left_right U V

theorem pair_static (h : f.Apart g) (U : S.Flag A) (V : S.Flag B) :
    (S.run f U).pair (S.run g V) = U.mean * V.mean :=
  pair_ports h S.screen U V

theorem apart_depth_reading (r κ s : ℝ) {X Y : S.Flag C}
    (h : ApartShown (S := S) X Y) :
    (depth κ s X).pair (reading r t Y) =
      (depth κ s X).mean * (reading r t Y).mean := by
  obtain ⟨_, _, _, _, h, ⟨U, rfl⟩, V, rfl⟩ := h
  rw [← run_depth, ← run_reading, pair_static h, Rack.mean_run, Rack.mean_run]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
