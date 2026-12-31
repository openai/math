module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WaveTransfer

/-!
# Smooth wave chord and speed

The discrete midpoint defect is bounded proportionally to `α`. We get a
second-order chord bound (also useful near endpoints) and distance
bounds in terms of the single step. We measure time in units of the
smoothing radius; one step has duration `beat` and `cadence` is the
grid speed in these units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

section Chord


private lemma discrete_max {i j k : ℤ} (hi : i ≤ k) (hj : k ≤ j) (f : ℤ → ℝ)
    (start : f i ≤ 0) (stop : f j ≤ 0)
    (recurrence : ∀ n, i < n → n < j → 2 * f n ≤ f (n + 1) + f (n - 1)) :
    f k ≤ 0 := by
  obtain ⟨m, mm, mx⟩ := Finset.exists_max_image (Finset.Icc i j) f
    (Finset.nonempty_Icc.mpr (hi.trans hj))
  simp only [Finset.mem_Icc] at mm mx
  refine (mx k ⟨hi, hj⟩).trans ?_
  by_contra! h
  suffices hlt : ∀ n, i ≤ n → n ≤ j → f n < f m from
    (lt_irrefl _ (hlt m mm.1 mm.2))
  refine Int.leInduction (fun _ => start.trans_lt h) (fun n ni ih nj => ?_)
  rcases nj.eq_or_lt with e|lt
  · rw [e]; exact stop.trans_lt h
  have b := recurrence (n + 1) (by omega) lt
  rw [add_sub_cancel_right] at b
  linarith only [b, ih (by omega), mx (n + 1 + 1) (by omega)]

variable {X : Type*} [MetricSpace X] [CAT0 X] {D : ℝ} {w : ℤ → X}

/-- Chord bound on increasing interval. -/
lemma discrete_chord {i j k : ℤ}
    (hw : ∀ n, dist (w n) (neighbors w n) ≤ D)
    (ij : i < j) (hi : i ≤ k) (hj : k ≤ j) :
    dist (w k) (interp (w i) (w j) ((k - i : ℝ) / (j - i : ℝ))) ≤
      D * (k - i:ℝ) * (j - k:ℝ) := by

  have hp : 0 < (j - i:ℝ) := sub_pos.mpr (by exact_mod_cast ij)
  let t (n : ℤ) := (n - i:ℝ) / (j - i:ℝ)
  let x n := interp (w i) (w j) (t n)
  have ht n (hn : i ≤ n) : 0 ≤ t n :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hp.le
  have ht' n (hn : n ≤ j) : t n ≤ 1 :=
    (div_le_one hp).mpr (sub_le_sub_right (by exact_mod_cast hn) _)
  refine sub_nonpos.mp (discrete_max hi hj
    (fun n => dist (w n) (x n) - D * (n - i:ℝ) * (j - n:ℝ))
    (by simp [x, t]) (by simp [x, t, div_self hp.ne']) (fun n ni nj => ?_))
  have md : neighbors x n = x n := by
    unfold neighbors x
    rw [interp_interp _ _ (ht _ (by omega)) (ht' _ (by omega)) (ht _ (by omega))
      (ht' _ (by omega)) (by norm_num) (by norm_num)]
    congr 1
    unfold t; push_cast; ring
  have step : dist (w n) (x n) ≤ D +
      ((1 - 1 / 2) * dist (w (n + 1)) (x (n + 1)) + 1 / 2 * dist (w (n - 1)) (x (n - 1))) := by
    rw [← md]
    exact (dist_triangle _ (neighbors w n) _).trans (add_le_add (hw _)
      (dist_interp_interp_le _ _ _ _ (by norm_num) (by norm_num)))
  push_cast
  linear_combination 2 * step


lemma discrete_diameter
    (hw : ∀ n, dist (w n) (neighbors w n) ≤ D)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {i j k : ℤ} (eq : (k : ℝ) = (1 - t) * i + t * j) :
    dist (w k) (interp (w i) (w j) t) ≤ D * (j - i:ℝ) ^ 2 := by
  have inc (i j : ℤ) (ij : i < j) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (eq : (k:ℝ) = (1 - t) * i + t * j) :
      dist (w k) (interp (w i) (w j) t) ≤ D * (j - i:ℝ) ^ 2 := by
    have hD := dist_nonneg.trans (hw i)
    have hp : 0 < (j - i:ℝ) := sub_pos.mpr (by exact_mod_cast ij)
    have hi : (i:ℝ) ≤ k := by nlinarith only [hp, ht, eq]
    have hj : (k:ℝ) ≤ j := by nlinarith only [hp, ht', eq]
    have te : (k - i:ℝ) / (j - i:ℝ) = t := by rw [div_eq_iff hp.ne', eq]; ring
    rw [← te]
    refine (discrete_chord hw ij (by exact_mod_cast hi) (by exact_mod_cast hj)).trans ?_
    rw [mul_assoc, sq]
    gcongr
  rcases lt_trichotomy i j with h|e|h
  · exact inc i j h t ht ht' eq
  · subst j
    have : k = i := by exact_mod_cast (show (k:ℝ)=i by rw [eq];ring)
    simp [this]

  · rw [← interp_one_sub, show ((j:ℝ) - i) ^ 2=((i:ℝ) - j) ^ 2 by ring]
    exact inc j i h (1 - t) (by linarith) (by linarith) (by rw [eq]; ring)

/-- First step controls the longer chord. -/
lemma discrete_step
    (hw : ∀ n, dist (w n) (neighbors w n) ≤ D)
    (edge : ∀ i, dist (w i) (w (i + 1)) = dist (w 0) (w 1))
    (i j : ℤ) :
    dist (w i) (w j) ≤ |(j - i : ℝ)| * dist (w 0) (w 1) ∧
    |(j - i : ℝ)| * dist (w 0) (w 1) ≤ dist (w i) (w j) + D * |(j - i : ℝ)| * (|(j - i : ℝ)| - 1) := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm, dist_comm (w i)]
    exact this j i (le_of_not_ge hij)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
  constructor
  · induction j, hij using Int.leInduction with
    | base => simp
    | succ j _ ih =>
      refine (dist_triangle _ (w j) _).trans ?_
      rw [edge]
      push_cast
      linear_combination ih
  rcases hij.eq_or_lt with e|hh
  · simp [e]
  have hp : 0 < (j - i:ℝ) := sub_pos.mpr (by exact_mod_cast hh)
  have hl : (i:ℝ) + 1 ≤ j := by exact_mod_cast hh
  have st := discrete_chord (k := i + 1) hw hh (by omega) (by omega)
  push_cast at st

  have w1 := le_trans (dist_triangle (w (i + 1)) _ (w i)) (add_le_add st le_rfl)
  rw [dist_comm (w (i + 1)), edge, dist_interp_left _ _
    (div_nonneg (by linarith) hp.le) ((div_le_one hp).mpr (by linarith))] at w1
  rw [div_mul_eq_mul_div] at w1
  rw [← sub_le_iff_le_add', le_div_iff₀ hp] at w1
  linear_combination w1

end Chord

open EN Lab

variable {ι : Type} [Fintype ι] {M : Lab finiteKit}
  {b b' : Box ι} {u : Option (Smooth ι M)}
  {H : Geo finiteKit} {w T : ℝ}

/-- Per-beat speed (metric units). -/
def Box.cadence (b : Box ι) (H : Geo finiteKit) (u : Option (Smooth ι M)) (T : ℝ) : ℝ :=
  dist (b.W H u T 0) (b.W H u T 1) / (timing u).beat

lemma Box.cadence_nonneg : 0 ≤ b.cadence H u T :=
  div_nonneg dist_nonneg (timing u).beat_pos.le

namespace Good
variable [ReadingComparisonResults] (g : Good H w)
include g

lemma neighbor (ht : 0 ≤ T) (j : ℤ) :
    dist (b.W H u T j) (neighbors (b.W H u T) j) ≤
      (timing u).beat ^ 2 * (4 * T * √w) := by
  have h := b.diffused H u T
  rw [h.eq j, dist_interp_left _ _ h.pos.le h.le, (timing u).beat_sq]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  let M0 := 4 * T * √w
  have h1 := Box.W_vs_Z (b:=b) (u:=u) g ht (j + 1) j
  have h2 := Box.W_vs_Z (b:=b) (u:=u) g ht (j - 1) j
  exact (geoConvex_closedBall (b.Z H u T j) M0).interp_mem h1 h2 _


lemma wave_chord (ht : 0 ≤ T)
    {t : ℝ} (hp : 0 ≤ t) (hl : t ≤ 1) {i j k : ℤ} (eq : (k : ℝ) = (1 - t) * i + t * j) :
    dist (b.W H u T k) (interp (b.W H u T i) (b.W H u T j) t) ≤
      4 * ((timing u).beat * (j - i:ℝ)) ^ 2 * T * √w :=
  (discrete_diameter (g.neighbor ht) hp hl eq).trans (le_of_eq (by ring))

lemma stride (b : Box ι) (u : Option (Smooth ι M)) (ht : 0 ≤ T)
    (i j : ℤ) :
    let m := (timing u).beat
    let h := m * |(j - i:ℝ)|
    let walk := h * b.cadence H u T
    let d := dist (b.W H u T i) (b.W H u T j)
    d ≤ walk ∧ walk ≤ d + 4 * h * (h - m) * T * √w := by
  have edge k : dist (b.W H u T k) (b.W H u T (k + 1)) =
      dist (b.W H u T 0) (b.W H u T 1) := by
    rw [← dist_push (b.wind u (-k)), Box.push_W, Box.push_W, add_neg_cancel,
      show k + 1+ -k=1 by omega]
  obtain ⟨a, d⟩ := discrete_step (g.neighbor ht) edge i j
  dsimp only
  have pm := (timing u).beat_pos
  rw [Box.cadence, mul_comm (timing u).beat, mul_assoc _ (timing u).beat (_ / _),
    mul_div_cancel₀ _ pm.ne']
  exact ⟨a, d.trans (le_of_eq (by ring))⟩


lemma cadence_le (ht : 0 ≤ T) :
    b.cadence H u T ≤ 8 * T * √w := by
  let q : ℤ := (timing u).q.val
  have h := (g.stride b u ht 0 q).2
  have hq : (q:ℝ) = (timing u).q.val := by unfold q; simp
  have hp : (0:ℝ) < (timing u).q.val := by positivity
  rw [Int.cast_zero, sub_zero, hq, abs_of_pos hp,
    show (timing u).beat * _ = 1 from inv_mul_cancel₀ hp.ne', one_mul] at h
  have pp := (timing u).beat_pos
  have k : 0 ≤ 4 * (timing u).beat * T * √w := by positivity
  linear_combination h + Box.W_diam (b:=b) (u:=u) g ht 0 q + k


lemma cadence_change {ε : ℝ} (hp : 0 < ε) (hle : ε ≤ 1)
    {c : Levels b b'} (fine : c.IsFine ε)
    (hb : b.Supports u) (hb' : b'.Supports u) (ht : 0 ≤ T) :
    |b'.cadence H u T - b.cadence H u T| ≤
      (1280 * dimCost ι + 4) * ε ^ (1 / 6:ℝ) * T * √w := by
  let r := ε ^ (1 / 6:ℝ)
  have rp : 0 < r := by unfold r; positivity
  have rl : r ≤ 1 := Real.rpow_le_one hp.le hle (by norm_num)
  let s := timing u
  have sp := s.beat_pos
  let j := ⌈r / s.beat⌉
  let h := s.beat * j
  have hr : r ≤ h := (div_le_iff₀' sp).mp (Int.le_ceil _)
  have h₁ : h ≤ 1 := by
    have i : j ≤ (s.q.val:ℤ) :=
      Int.ceil_le.mpr ((div_le_iff₀' sp).mpr (by
        rw [Int.cast_natCast, Scale.beat, inv_mul_cancel₀ (by positivity)]
        exact rl))
    unfold h
    exact (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ s.q.val by exact_mod_cast i)
      sp.le).trans (inv_mul_cancel₀ (by positivity : (s.q.val:ℝ)≠0)).le
  have hsmall : h - s.beat ≤ r := by
    have jlt : (j:ℝ) - 1 < r / s.beat := by
      rw [sub_lt_iff_lt_add]
      exact Int.ceil_lt_add_one _
    have := (lt_div_iff₀' sp).mp jlt
    unfold h; linarith

  have hpos := rp.trans_le hr
  have len : (timing u).beat * |(j:ℝ)- (0:ℤ)| = h := by
    rw [Int.cast_zero, sub_zero, ← abs_of_pos (timing u).beat_pos, ← abs_mul]
    exact abs_of_pos hpos
  let d (b : Box ι) := dist (b.W H u T 0) (b.W H u T j)
  have step (b : Box ι) : d b ≤ h * b.cadence H u T ∧
      h * b.cadence H u T ≤ d b + 4 * h * r * T * √w := by
    have st := g.stride b u ht 0 j
    dsimp only at st
    rw [len] at st
    exact ⟨st.1, st.2.trans (by gcongr)⟩

  have de : |d b' - d b| ≤ 1280 * dimCost ι * h * r * T * √w := by
    unfold d
    rw [← (c.pad H T M).isometry.dist_eq (b.W H u T 0), ← Real.dist_eq]
    refine (dist_dist_dist_le ..).trans ((add_le_add
      (Levels.wave g ht hp.le hle fine hb hb' 0 (by simp))
      (Levels.wave g ht hp.le hle fine hb hb' j ((abs_of_pos hpos).trans_le h₁))).trans ?_)
    rw [show ε ^ (1 / 3:ℝ) = r ^ 2 from by unfold r; rw [← Real.rpow_mul_natCast hp.le]; norm_num]
    have dc : 0 < dimCost ι := by unfold dimCost;positivity
    linear_combination 1280 * dimCost ι * r * T * √w * hr


  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
  obtain ⟨m, p⟩ := abs_le.mp de
  apply abs_le.mpr
  constructor
  · linear_combination m + (step b).2 + (step b').1
  · linear_combination p + (step b').2 + (step b).1

end Good

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
