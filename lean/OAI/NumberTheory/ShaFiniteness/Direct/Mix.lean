module

public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

/-!
# Mixing and grading flags

These definitions handle arbitrary finite direct decompositions; in particular
ones coming from coordinate projectors in the spectator ring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

universe u
variable {L : Type u} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

section
variable [FTh L]

/-- Cutwise splitting. -/
def Fits (x : F L) : Prop := ∀ t, b.Split (cut x t)

/-- Assemble a blockwise choice. The fit condition on inputs is not required. -/
def mix (x : ι → F L) : F L :=
  assemble (F L) (fun t => b.glue fun i => cut (x i) t)

/-- Scalar scores per block. -/
def flag (s : ι → ℝ) : F L := b.mix fun i => anchor (s i)

/-- Translation by a block score. -/
def add (x : F L) (s : ι → ℝ) : F L := b.mix fun i => shift x (s i)

/-- Grade in block order. -/
def grF [LinearOrder ι] (x : F L) : F L := pushF b.grade x
end

lemma gap_glue (A C : ι → L) :
    gap (b.glue A) (b.glue C) ≤ ∑ i, gap (A i) (C i) := by
  rw [(b.split_glue A).gap_eq (b.split_glue C)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [block_inf_glue, block_inf_glue]
  exact gap_inf_left_le _ _ _

lemma dist_glue (A C : ι → L) :
    dist (b.glue A) (b.glue C) ≤ ∑ i, dist (A i) (C i) := by
  simp_rw [dist_eq_d1, d1_eq, Finset.sum_add_distrib]
  exact add_le_add (b.gap_glue ..) (b.gap_glue ..)

lemma continuous_glue : Continuous b.glue := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => b.dist_glue y x) ?_
  have hc : Continuous fun y : ι → L => ∑ i, dist (y i) (x i) := by fun_prop
  simpa using hc.tendsto x

private lemma abs_tail (f : ℝ → L) (t : ℝ) :
    |tailLen f t| = dist (f t) (if t ≤ 0 then ⊤ else ⊥) := by
  unfold tailLen; split
  · rw [dist_top, abs_of_nonpos (sub_nonpos.mpr (len_le_total _))]
    ring
  · rw [sub_zero, dist_bot, abs_of_nonneg (len_nonneg _)]

variable [FTh L]

lemma cut_mix (x : ι → F L) (t : ℝ) :
    cut (b.mix x) t = b.glue fun i => cut (x i) t := by
  refine congrFun (cut_assemble ⟨fun _ _ h => b.mono_glue fun i => antitone_cut _ h,
    fun t => b.continuous_glue.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun i => cut_left (x i) t), ?_⟩) t
  refine (integrable_finsetSum Finset.univ fun i _ => (isFil_cut (x i)).tail.abs).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (by fun_prop) |>.mul ?_
    have anti : Antitone fun t => len (b.glue fun i => cut (x i) t) :=
      fun _ _ h => len_mono (b.mono_glue fun i => antitone_cut _ h)
    exact anti.measurable.aestronglyMeasurable.sub
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro v
    have h : b.glue (fun _ => if v ≤ 0 then ⊤ else ⊥) = if v ≤ 0 then ⊤ else ⊥ := by
      by_cases v ≤ 0
      · simpa [*] using show b.glue _ = _ from b.split_top
      · simpa [*] using show b.glue _ = _ from b.split_bot
    simp_rw [Real.norm_eq_abs, abs_mul, abs_tail, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    conv_lhs => rw [← h]
    apply dist_glue

lemma fits_mix (x : ι → F L) : b.Fits (b.mix x) := by
  intro t; rw [cut_mix]; apply split_glue

lemma fits_flag (s : ι → ℝ) : b.Fits (b.flag s) := b.fits_mix _

lemma fits_add (x : F L) (s : ι → ℝ) : b.Fits (b.add x s) := b.fits_mix _

lemma cut_flag (s : ι → ℝ) (t : ℝ) : cut (b.flag s) t = b.mask {i | t ≤ s i} := by
  classical
  simp [flag, cut_mix, cut_anchor, mask_eq_glue]

lemma cut_add (x : F L) (s : ι → ℝ) (t : ℝ) :
    cut (b.add x s) t = b.glue fun i => cut x (t - s i) := by
  simp [add, cut_mix, cut_shift]

@[simp] lemma fits_anchor (t : ℝ) : b.Fits (anchor t) := by
  intro _; rw [cut_anchor]; split <;> simp

@[simp] lemma fits_zero : b.Fits 0 := by
  intro _; rw [cut_zero]; split <;> simp

lemma Fits.mix_const {b : Blocks L ι} {x} (hx : b.Fits x) : b.mix (fun _ => x) = x :=
  cut_ext fun t => (cut_mix ..).trans (hx t)

lemma Fits.ext {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (h : ∀ i t, b.block i ⊓ cut x t = b.block i ⊓ cut y t) : x = y :=
  cut_ext fun t => (hx t).ext (hy t) fun i => h i t

lemma Fits.shift {b : Blocks L ι} {x} (hx : b.Fits x) (s : ℝ) : b.Fits (shift x s) := by
  intro t; rw [cut_shift]; apply hx

lemma mono_mix : Monotone b.mix := by
  intro x y h; apply le_iff_cut.mpr
  intro t; rw [cut_mix, cut_mix]
  exact b.mono_glue fun i => cut_mono (h i) _

lemma mix_mix (x : ι → ι → F L) :
    b.mix (fun i => b.mix (x i)) = b.mix fun i => x i i := by
  apply (b.fits_mix _).ext (b.fits_mix _)
  intro _ _; simp [cut_mix]

lemma shift_mix (x : ι → F L) (s : ℝ) :
    shift (b.mix x) s = b.mix (fun i => shift (x i) s) := by
  apply cut_ext; intro _; simp [cut_shift, cut_mix]

lemma add_mix (x : ι → F L) (s : ι → ℝ) :
    b.add (b.mix x) s = b.mix fun i => shift (x i) (s i) := by
  simp [add, shift_mix, mix_mix]

lemma add_add (x : F L) (s t : ι → ℝ) : b.add (b.add x s) t = b.add x (s+t) := by
  unfold add; simp [shift_mix, mix_mix, shift_shift]

lemma Fits.add_zero {b : Blocks L ι} {x} (hx : b.Fits x) : b.add x 0 = x := by
  simp [add, hx.mix_const]

lemma mix_cap {x : ι → F L} {s t : ℝ} (h : ∀ i, InCap s t (x i)) : InCap s t (b.mix x) :=
  ⟨(b.fits_anchor _).mix_const.ge.trans (b.mono_mix fun i => (h i).1),
   (b.mono_mix (fun i => (h i).2)).trans (b.fits_anchor _).mix_const.le⟩

end OAI.NumberTheory.ShaFiniteness.Blocks
