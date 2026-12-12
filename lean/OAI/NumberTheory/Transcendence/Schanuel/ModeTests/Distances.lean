module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Volume
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Arrays
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # From volume to distance (§K5)

A *tuned* family of points is readable even with arbitrary shifts
(after a prescribed change of rows). Volumes agree to o(1) because
the row determinant correction is common. Thus calls between tuned
families agree to o(1) (a call is a volume difference). Finally in
fixed strips, tail-square differences compare by mean value, and
the distances also agree.

For distance comparison the change-of-rows needn't even preserve Cell.
Extreme condition numbers, for example coming from the output mode
weights, are not an issue.

-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Filter ShiftedLattice Topology

variable [Sound] {p : Plan}

/-- A prescribed row change. -/
structure DistanceTest (X : Rack) where
  mat (n : ℕ) : Mats (X n).toFrame (X n)
  surj (n b) : Surj (mat n b)

/-- Pushing the shifted lattices through the given dial yields a
readable wave. -/
def Tuned (f : SelectedScales p) (D : Dim) (X : Rack) (m : DistanceTest X) (x : On f X) : Prop :=
  ∀ t : ℝ, Reads f D (fun n => (X n).bulk) (fun n => X n)
    (fun i s => (shift (x i s).val t).push (X _) _ (m.surj _))

namespace Tuned

variable {f : SelectedScales p} {D : Dim} {X : Rack} {m : DistanceTest X} {x y : On f X}

theorem congr (h : Tuned f D X m x) (e : ∀ᶠ i in f.V, ∀ s, x i s = y i s) :
    Tuned f D X m y :=
  fun t => (h t).congr (e.mono fun _ hi s => by rw [hi s])

theorem raised (h : Tuned f D X m x) (a : ℝ) :
    Tuned f D X m (fun i s => shift (x i s) a) :=
  fun t => (h (a+t)).congr (.of_forall fun i s => by rw [←shift_shift]; rfl)

theorem sup (h : Tuned f D X m x) (k : Tuned f D X m y) :
    Tuned f D X m (fun i s => x i s ⊔ y i s) := by
  intro t
  apply ((h t).sup (k t)).congr
  refine .of_forall fun i s => eq_of_forall_ge_iff fun _ => ?_
  rw [sup_le_iff, Lat.push_le, Lat.push_le, Lat.push_le, ← Lat.sup_arrow, ← shift_sup]
  rfl

theorem volume (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (s s' : p.P) :
    Tendsto (fun i => vol (x i s) - vol (x i s')) f.V (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(h 0).vol hf (half_pos hε)] with i hi
  specialize hi s s'
  rw [shift_zero, shift_zero, Lat.vol_gl, Lat.vol_gl] at hi

  rw [add_sub_add_right_eq_sub, ← Cell.liftH_vol, ← Cell.liftH_vol, liftH_ht,
    liftH_ht, ← map_sub] at hi
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [abs_le]
  have hh : StrictMono (algebraMap ℝ (RealGerm cloud)) := algebraMap_strictMono _
  refine ⟨hh.le_iff_le.mp ?_, hh.le_iff_le.mp (abs_le.mp hi).2⟩
  rw [map_neg]
  exact (abs_le.mp hi).1

theorem calls (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    (s s' : p.P) (t : ℝ) :
    Tendsto (fun i => call (x i s) (y i s) t - call (x i s') (y i s') t)
      f.V (𝓝 0) := by
  have q := ((k.sup (h.raised t)).volume hf s s').sub ((h.raised t).volume hf s s')
  rw [sub_self] at q
  exact q.congr fun i => sub_sub_sub_comm ..

theorem calls_at (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    (s s' : p.P)
    (t : f.I → ℝ) (M : ℝ) (ht : ∀ᶠ i in f.V, t i ∈ Set.Icc 0 M) :
    Tendsto (fun i => call (x i s) (y i s) (t i) - call (x i s') (y i s') (t i))
      f.V (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (f.V.map t) ht
  change Tendsto t f.V (𝓝 c) at hc
  apply (calls hf h k s s' c).congr_dist
  have r := (tendsto_iff_dist_tendsto_zero.mp hc).const_mul 2
  rw [mul_zero] at r
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) r
  rw [dist_comm, two_mul]
  apply (dist_sub_sub_le ..).trans
  exact add_le_add
    (by simpa using (lipschitz_call (x i s) (y i s)).dist_le_mul (t i) c)
    (by simpa using (lipschitz_call (x i s') (y i s')).dist_le_mul (t i) c)

theorem tails (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    {M : ℝ} (hM : 0 < M) (hs : ∀ᶠ i in f.V, ∀ s, Strip (x i s) (y i s) M)
    (s s' : p.P) :
    Tendsto (fun i => tail (x i s) (y i s) 0 ^ 2 - tail (x i s') (y i s') 0 ^ 2)
      f.V (𝓝 0) := by
  let A i t := tail (x i s) (y i s) t ^ 2 - tail (x i s') (y i s') t ^ 2
  let B i t := call (x i s) (y i s) t - call (x i s') (y i s') t
  have der i t : HasDerivAt (A i) (-2 * B i t) t := by
    unfold B
    rw [mul_sub,neg_mul,neg_mul]
    exact (tail_sq_hasDerivAt ..).sub (tail_sq_hasDerivAt ..)
  choose t ht he using fun i =>
    exists_hasDerivAt_eq_slope (A i) (fun t => -2 * B i t) hM
      (fun z _ => (der i z).continuousAt.continuousWithinAt)
      (fun z _ => der i z)

  have q : Tendsto (fun i => 2 * M * B i (t i)) f.V (𝓝 (2 * M * 0)) :=
    (calls_at hf h k s s' t M (.of_forall fun i => Set.Ioo_subset_Icc_self (ht i))).const_mul _
  rw [mul_zero] at q
  apply q.congr'
  filter_upwards [hs] with i hi
  have van (r) : tail (x i r) (y i r) M = 0 := by
    simpa only [tail_shift_left,zero_add] using tail_zero_of_le (hi r).2
  have ha : A i M = 0 := by simp [A,van]
  specialize he i
  rw [ha, sub_zero, eq_div_iff hM.ne'] at he
  change 2 * M * B i (t i) = A i 0
  linarith only [he]

theorem distance (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    {M : ℝ} (hs : ∀ᶠ i in f.V, ∀ s, Strip (x i s) (y i s) M)
    (s s' : p.P) :
    Tendsto (fun i => dist (x i s) (y i s) - dist (x i s') (y i s'))
      f.V (𝓝 0) := by
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hh := hs.mono fun _ hi s => (hi s).mono (le_max_left M 1)

  have q := (tails hf h k hm hh s s').add
    (tails hf k h hm (hh.mono fun _ hi s => (hi s).symm) s s')
  rw [add_zero] at q
  have q' : Tendsto (fun i => dist (x i s) (y i s) ^ 2 - dist (x i s') (y i s') ^ 2)
      f.V (𝓝 0) :=
    q.congr fun i => by rw [dist_sq_tail, dist_sq_tail]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have lim := q'.abs.sqrt
  rw [abs_zero,Real.sqrt_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) lim
  have cut {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖a-b‖ ≤ √|a^2-b^2| := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), sq]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith))
      (abs_nonneg _)
  exact cut dist_nonneg dist_nonneg

end Tuned

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
