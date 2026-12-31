module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Cube
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.Geometry.Langlands.CAT0Circumcenters
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Center calculation in a cube

Independent slots `E i` give a bound
`∑ i, meter F (E i) ≤ meter F ⊤` by step decomposition.
Since meters are concave and top meter affine, specified meter values
in the equality case pass to closed convex hulls and in particular centers.

Moreover rank-preserving lattice isomorphisms act by isometries
on the cube. So for a center of an orbit, each cut is invariant.
If the action within slots is irreducible, each cut-slot meet is zero or full.

For such flags ("locked") distances depend only on the meter values.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open Geometry.Langlands Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

instance : Nonempty (cube L) := ⟨tag ⊥⟩

def meter (F : cube L) (x : L) := pairing F.val (Score2.ind x)

theorem meter_tag (x y : L) : meter (tag x) y = rk (x ⊓ y) := by
  rw [meter, Score2.pairing_eq]
  exact Score.ind_pair_ind x y

theorem dist_tag (x y : L) : dist (tag x) (tag y)^2 = rk x + rk y - 2 * rk (x ⊓ y) := by
  change dist (tag x).val (tag y).val ^ 2 = _
  rw [dist_sq_eq, ← pairing_self, ← pairing_self]
  change meter (tag x) x + meter (tag y) y - 2 * meter (tag x) y = _
  simp [meter_tag]

abbrev beat (x y : L) : cube L := interp (tag x) (tag y) (1/2)

theorem beat_split (x y : L) : beat x y = beat (x ⊓ y) (x ⊔ y) := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  refine (dist_interp_interp_sq_le _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  simp only [dist_tag]
  simp
  linarith only [rk_sup_add_rk_inf x y]

variable {ι : Type*}

theorem beat_bound (x y : ι → L) :
    Bornology.IsBounded (Set.range (fun i => beat (x i) (y i))) := by
  let B := 2 * rk (⊤ : L) + 1
  have h (a b : L) : dist (tag a) (tag b) ≤ B := by
    have := dist_tag a b
    nlinarith [rk_mono (le_top (a := a)), rk_mono (le_top (a := b)), rk_nonneg (a ⊓ b)]
  exact Metric.isBounded_range_iff.mpr ⟨B, fun i j =>
    (dist_interp_interp_le _ _ _ _ (by norm_num) (by norm_num)).trans (by linarith only [h (x i) (x j), h (y i) (y j)])⟩

def fuse (x y : ι → L) : cube L := geoCenter (Set.range (fun i => beat (x i) (y i)))

private theorem fuse_pair [Nonempty ι] (x y : ι → L) (z : Score2 L) {a : ℝ}
    (h : ∀ i, 2 * a ≤ pairing (tag (x i ⊓ y i)).val z + pairing (tag (x i ⊔ y i)).val z) :
    a ≤ pairing (fuse x y).val z := by
  let T : Set (cube L) := {F | a ≤ pairing F.val z}
  have ic : Isometry (Subtype.val : cube L → Score2 L) := isometry_subtype_coe
  refine geoCenter_mem (Set.range_nonempty _) (beat_bound x y) (t := T) ?_ ?_ ?_
  · intro F hf G hg t ht ht'
    change a ≤ pairing (interp F G t).val z
    rw [ic.interp]
    refine le_trans ?_ (pairing_interp_ge _ _ _ ht ht')
    exact (show a = (1-t)*a+t*a by ring).le.trans (add_le_add
      (mul_le_mul_of_nonneg_left hf (by linarith)) (mul_le_mul_of_nonneg_left hg ht))
  · exact isClosed_le continuous_const (continuous_subtype_val.pairing continuous_const)
  · rintro _ ⟨i, rfl⟩
    change a ≤ pairing (beat ..).val z
    rw [beat_split, beat, ic.interp]
    refine le_trans ?_ (pairing_interp_ge _ _ _ (by norm_num) (by norm_num))
    linarith only [h i]

theorem fuse_meter_lower [Nonempty ι] (x y : ι → L) (z : L) {a : ℝ}
    (h : ∀ i, 2 * a ≤ rk ((x i ⊓ y i) ⊓ z) + rk ((x i ⊔ y i) ⊓ z)) :
    a ≤ meter (fuse x y) z := by
  apply fuse_pair
  intro i
  rw [← meter, ← meter, meter_tag, meter_tag]
  exact h i

theorem fuse_meter_upper [Nonempty ι] (x y : ι → L) {a : ℝ}
    (h : ∀ i, rk (x i) + rk (y i) ≤ 2 * a) :
    meter (fuse x y) ⊤ ≤ a := by
  have P (F : cube L) : pairing F.val (Score2.constant (-1)) = -meter F ⊤ := by
    rw [meter, Score2.pairing_eq, Score2.pairing_eq]
    simp
  rw [← neg_le_neg_iff, ← P]
  apply fuse_pair
  intro i
  rw [P, P, meter_tag, meter_tag, inf_top_eq, inf_top_eq]
  linarith only [rk_sup_add_rk_inf (x i) (y i), h i]

section Rotate

variable (e : L ≃o L)

def rotateScore (F : cube L) : Score L where
  ge t := e (F.val.ge t)
  ge_eq t := by simp only [← e.map_iInf]; exact congrArg e (F.val.ge_eq t)
  iSup_ge_eq_top := by rw [← e.map_iSup, Score.iSup_ge_eq_top, e.map_top]
  iInf_ge_eq_bot := by rw [← e.map_iInf, Score.iInf_ge_eq_bot, e.map_bot]

omit [CutOK L] in
theorem rotateRange (F : cube L) : (rotateScore e F).InRange 0 1 := by
  have he (a t : ℝ) : e ((Score.constant a).ge t) = (Score.constant a).ge t := by
    rw [Score.ge_constant]
    split <;> simp
  exact ⟨fun t => (he 0 t).symm.le.trans (e.monotone (F.property.1 t)),
    fun t => (e.monotone (F.property.2 t)).trans (he 1 t).le⟩

def rotate (F : cube L) : cube L :=
  ⟨⟨_, (rotateRange e F).l2⟩, rotateRange e F⟩

theorem rotateTag (x : L) : rotate e (tag x) = tag (e x) := by
  ext t
  change e ((Score.ind x).ge t) = (Score.ind (e x)).ge t
  rw [Score.ge_ind, Score.ge_ind]
  split_ifs <;> simp

variable (he : ∀ x, rk (e x) = rk x)
include he

theorem isometry_rotate : Isometry (rotate e) := by
  have cut (F : cube L) (t) : (rotate e F).val.ge t = e (F.val.ge t) := rfl
  have meter (F : cube L) (x) :
      (rotate e F).val.pair (.ind (e x)) = F.val.pair (.ind x) := by
    rw [(Score.pair_ind_by_layer (rotate e F).val.l2.l1 _).2,
      (Score.pair_ind_by_layer F.val.l2.l1 _).2]
    simp only [cut, ← map_inf, he]
  have mean (F : cube L) : (rotate e F).val.mean = F.val.mean := by
    simpa only [map_top, Score.pair_ind_top] using meter F ⊤
  have pair (F G : cube L) :
      pairing (rotate e F).val (rotate e G).val = pairing F.val G.val := by
    rw [Score2.pairing_eq, Score2.pairing_eq,
      ((rotate e F).val.l2.pair_by_layer (rotate e G).val.l2).2,
      (F.val.l2.pair_by_layer G.val.l2).2]
    simp only [Score.pairLayer, cut, meter, mean]
  apply isometry_iff_dist_eq.mpr
  intro F G
  change dist (rotate e F).val (rotate e G).val = dist F.val G.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq F.val,
    ← pairing_self, ← pairing_self, pair, pair, pair, pairing_self, pairing_self]

theorem fuse_fixed [Nonempty ι] (x y : ι → L)
    (h : ∀ i, ∃ j, e (x j) = x i ∧ e (y j) = y i) (t : ℝ) :
    e ((fuse x y).val.ge t) = (fuse x y).val.ge t := by
  change (rotate e (fuse x y)).val.ge t = _
  unfold fuse
  rw [geoCenter_fixed (Set.range_nonempty _) (beat_bound x y) _
    (fun a b => ((isometry_rotate e he).dist_eq a b).le)]
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hx, hy⟩ := h i
  refine ⟨_, ⟨j, rfl⟩, ?_⟩
  change rotate e (beat (x j) (y j)) = beat _ _
  rw [beat, (isometry_rotate e he).interp, rotateTag, rotateTag, hx, hy, beat]

end Rotate

open Finset
variable {J : Type*} [Fintype J] {E : J → L}

def total (E : J → L) (x : L) := ∑ j, rk (x ⊓ E j)

structure Console (E : J → L) : Prop where
  finite (F : cube L) : F.val.FiniteStep
  pos (j) : 0 < rk (E j)
  bound (x) : total E x ≤ rk x

structure Locked (E : J → L) (F : cube L) (m : J → ℝ) : Prop where
  volume : meter F ⊤ = ∑ j, m j
  meters (j) : meter F (E j) = m j
  all (t j) : F.val.ge t ⊓ E j = ⊥ ∨ E j ≤ F.val.ge t

namespace Console

variable (c : Console E)
include c

theorem meter_steps (F : cube L) (x : L) :
    meter F x = ∑ a ∈ steps F, stepWt F a * rk (a ⊓ x) := by
  rw [meter, pairing_comm, pair_cube_steps (c.finite F)]
  apply sum_congr rfl
  intro a _
  rw [pairing_comm]
  exact congrArg _ (meter_tag a x)

theorem top_gap (F : cube L) :
    meter F ⊤ - (∑ j, meter F (E j)) =
    ∑ a ∈ steps F, stepWt F a * (rk a - total E a) := by
  simp_rw [c.meter_steps]
  rw [sum_comm (s := univ), ← sum_sub_distrib]
  simp only [inf_top_eq, ← mul_sum, total, mul_sub]

omit [CutOK L] in
theorem term_nonneg (F : cube L) (a : L) :
    0 ≤ stepWt F a * (rk a - total E a) :=
  mul_nonneg MeasureTheory.measureReal_nonneg (sub_nonneg.mpr (c.bound _))

theorem meters_sum (F : cube L) : ∑ j, meter F (E j) ≤ meter F ⊤ := by
  rw [← sub_nonneg, c.top_gap]
  exact sum_nonneg (fun _ _ => c.term_nonneg ..)

theorem fuse_locked [Nonempty ι] (x y : ι → L) (m : J → ℝ)
    (hs : ∀ i j, 2 * m j ≤ rk (x i ⊓ y i ⊓ E j) + rk ((x i ⊔ y i) ⊓ E j))
    (ht : ∀ i, rk (x i) + rk (y i) = 2 * ∑ j, m j)
    (ha : ∀ t j, (fuse x y).val.ge t ⊓ E j = ⊥ ∨ E j ≤ (fuse x y).val.ge t) :
    Locked E (fuse x y) m := by
  have htop := fuse_meter_upper x y (fun i => (ht i).le)
  have hm (j) : m j ≤ meter (fuse x y) (E j) :=
    fuse_meter_lower _ _ _ fun i => hs i j
  have htotal := c.meters_sum (fuse x y)
  have hb := sum_le_sum (s := univ) (fun j _ => hm j)
  refine ⟨htop.antisymm (hb.trans htotal), fun j => ?_, ha⟩
  exact ((sum_eq_sum_iff_of_le (fun j _ => hm j)).mp
    (hb.antisymm (htotal.trans htop)) j (mem_univ j)).symm

variable {F G : cube L} {m n : J → ℝ}

theorem full_step (hf : Locked E F m)
    {a : L} (ha : a ∈ steps F) (hne : stepWt F a ≠ 0) : rk a = total E a := by
  have he := c.top_gap F
  simp only [hf.volume, hf.meters, sub_self] at he
  have he' := (sum_eq_zero_iff_of_nonneg (fun _ _ => c.term_nonneg ..)).mp he.symm a ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hne)

omit [CutOK L] in
theorem full_inf {a b : L} (ha : rk a = total E a) (hb : rk b = total E b) :
    rk (a ⊓ b) = total E (a ⊓ b) := by
  have hs : total E a + total E b ≤ total E (a ⊔ b) + total E (a ⊓ b) := by
    simp only [total, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← rk_sup_add_rk_inf]
    exact add_le_add
      (rk_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)))
      (rk_mono (le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_right.trans inf_le_right)))
  linarith only [hs, ha, hb, c.bound (a ⊔ b), c.bound (a ⊓ b), rk_sup_add_rk_inf a b]

theorem slot (hf : Locked E F m) {a : L} (ha : a ∈ steps F) (b : L) (j : J) :
    rk (a ⊓ b ⊓ E j) =
      (rk (a ⊓ E j) / rk (E j)) * rk (b ⊓ E j) := by
  obtain ⟨t, rfl⟩ := (mem_steps (c.finite F) _).mp ha
  rw [inf_comm (F.val.ge _) b, inf_assoc]
  rcases hf.all t j with h0 | h1
  · rw [h0, inf_bot_eq, rk_bot, zero_div, zero_mul]
  · rw [inf_eq_right.mpr h1, div_self (c.pos j).ne', one_mul]

theorem meter_step (hf : Locked E F m) (hg : Locked E G n)
    {a : L} (ha : a ∈ steps F) (hne : stepWt F a ≠ 0) :
    meter G a = ∑ j, (n j / rk (E j)) * rk (a ⊓ E j) := by
  simp_rw [← hg.meters, c.meter_steps, sum_div, sum_mul]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro b hb
  by_cases hb' : stepWt G b = 0
  · simp [hb']
  rw [inf_comm b a, c.full_inf (c.full_step hf ha hne) (c.full_step hg hb hb'),
    total, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [c.slot hf ha]
  ring

theorem pair_locked (hf : Locked E F m) (hg : Locked E G n) :
    pairing F.val G.val = ∑ j, (n j / rk (E j)) * m j := by
  rw [pairing_comm, pair_cube_steps (c.finite F)]
  simp_rw [← hf.meters, c.meter_steps F, mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro a ha
  by_cases ha' : stepWt F a = 0
  · simp [ha']
  rw [← meter, c.meter_step hf hg ha ha', mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem dist_locked (hf : Locked E F m) (hg : Locked E G n) :
    dist F G ^ 2 = ∑ j, (m j - n j)^2 / rk (E j) := by
  change dist F.val G.val ^ 2 = _
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, c.pair_locked hf hg,
    c.pair_locked hf hf, c.pair_locked hg hg, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Console

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
