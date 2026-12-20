module

public import OAI.NumberTheory.ShaFiniteness.Direct.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]
variable (b : Blocks L ι) [FlagTheory.{u}]

lemma Fits.dist_sq_add_diff {b : Blocks L ι} {x y z}
    (hx : b.Fits x) (hy : b.Fits y) (hz : b.Fits z) (s : ι → ℝ) (η : ℝ) :
    dist (b.add x s) (b.add z (η • s)) ^ 2 - dist (b.add y s) (b.add z (η • s)) ^ 2 =
      (dist x z ^ 2 - dist y z ^ 2) +
      2 * (1 - η) * (pair x (b.flag s) - pair y (b.flag s)) := by
  rw [(b.fits_add _ _).dist_sq (b.fits_add _ _), (b.fits_add _ _).dist_sq (b.fits_add _ _),
    hx.dist_sq hz, hy.dist_sq hz, hx.pair_eq (b.fits_flag _), hy.pair_eq (b.fits_flag _)]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [restr_add, restr_flag, dist_sq_shift_both, Pi.smul_apply, smul_eq_mul, pair_anchor]
  ring

variable [LinearOrder ι]

omit [FlagTheory.{u}] in
lemma grade_grade : Grade 1 b.grade where
  nonneg := zero_le_one
  top := b.split_top.grade
  mono := b.mono_grade
  len_eq _ := by rw [len_grade, one_mul]

lemma cut_grF (x : F L) (t : ℝ) : cut (b.grF x) t = b.grade (cut x t) :=
  b.grade_grade.toPush.cut_push x t

lemma fits_grF (x : F L) : b.Fits (b.grF x) := by
  intro t
  rw [cut_grF]
  apply split_grade

lemma Fits.grF {b : Blocks L ι} {x} (hx : b.Fits x) : b.grF x = x :=
  cut_ext fun t => (b.cut_grF ..).trans (hx t).grade

lemma mono_grF : Monotone b.grF :=
  b.grade_grade.toPush.push_mono

lemma dist_sq_grF (x y : F L) : dist (b.grF x) (b.grF y) ^ 2 ≤ dist x y ^ 2 :=
  (b.grade_grade.toPush.dist_push_sq_le x y).trans_eq (one_mul _)

lemma d1_grF (x y : F L) : d1 (b.grF x) (b.grF y) ≤ d1 x y :=
  (b.grade_grade.toPush.d1_push_le x y).trans_eq (one_mul _)

lemma le_pair_grF (x y : F L) : pair x y ≤ pair (b.grF x) (b.grF y) :=
  (one_mul _).ge.trans (b.grade_grade.le_pair_push x y)

variable (s : ι → ℝ) (T : F L → F L)

/-- One descent step with offset `s`. -/
def step (x : F L) :=
  b.add (b.grF (halfChord (b.add x s) (T (b.add x s)))) (-s)

lemma fits_step (x : F L) : b.Fits (b.step s T x) := b.fits_add _ _

lemma add_step (x : F L) :
    b.add (b.step s T x) s = b.grF (halfChord (b.add x s) (T (b.add x s))) := by
  rw [step, add_add, neg_add_cancel, (b.fits_grF _).add_zero]

lemma mono_step (h : Monotone T) : Monotone (b.step s T) :=
  fun _ _ le => b.mono_add _ (b.mono_grF (chord_mono (b.mono_add _ le) (h (b.mono_add _ le)) _))

lemma step_anchor (t : ℝ) (h : T (shift (b.flag s) t) = shift (b.flag s) t) :
    b.step s T (anchor t) = anchor t := by
  rw [← add_anchor] at h
  rw [step, h, halfChord_self, (b.fits_add _ _).grF,
    add_add, add_neg_cancel, (b.fits_anchor _).add_zero]

lemma cap_step (hm : Monotone T) (h : ∀ t, T (shift (b.flag s) t) = shift (b.flag s) t)
    {x : F L} {a c} (hx : InCap a c x) : InCap a c (b.step s T x) :=
  ⟨(b.step_anchor _ _ _ (h _)).ge.trans (b.mono_step s T hm hx.1),
    (b.mono_step s T hm hx.2).trans (b.step_anchor _ _ _ (h _)).le⟩

lemma le_pair_step (hT : Isometry T) (hz : T 0 = 0) (h : T (b.flag s) = b.flag s)
    {x} (hx : b.Fits x) :
    pair x (b.flag s) ≤ pair (b.step s T x) (b.flag s) := by
  rw [← add_le_add_iff_right (pair (b.flag s) (b.flag s)), ← hx.pair_add (b.fits_flag _),
    ← (b.fits_step _ _ _).pair_add (b.fits_flag _), add_step]
  have hgr := b.le_pair_grF (halfChord (b.add x s) (T (b.add x s))) (b.flag s)
  rw [(b.fits_flag _).grF] at hgr
  refine le_trans ?_ hgr
  have hpair (y : F L) : pair (T y) (b.flag s) = pair y (b.flag s) := by
    unfold pair size
    rw [show dist (T y) 0 = dist y 0 by rw [← hT.dist_eq y 0, hz],
      show dist (T y) (b.flag s) = dist y (b.flag s) by rw [← hT.dist_eq y (b.flag s), h]]
  exact le_trans (by rw [hpair]; exact le_of_eq (by ring)) (pair_chord ..)

/-- Descent with the comparison offset reduced to `η • s`. -/
lemma step_energy (hT : Isometry T) {x y} (hx : b.Fits x) (hy : b.Fits y) (η : ℝ)
    {ε} (hε : dist (T (b.add y (η • s))) (b.add y (η • s)) ≤ ε) :
    dist (b.step s T x) y ^ 2 +
      2 * (1 - η) * (pair (b.step s T x) (b.flag s) - pair x (b.flag s)) +
      dist (T (b.add x s)) (b.add x s) ^ 2 / 4 ≤
    dist x y ^ 2 + ε * (dist (b.add x s) (b.add y (η • s)) + ε / 2) := by
  have hd := (b.fits_step s T x).dist_sq_add_diff hx hy s η
  rw [add_step] at hd
  set X := b.add x s
  set Y := b.add y (η • s)
  have hg := b.dist_sq_grF (halfChord X (T X)) Y
  rw [show b.grF Y = Y from (b.fits_add _ _).grF, dist_comm (halfChord ..)] at hg
  have hm := hg.trans (half_cn ..)
  rw [dist_comm Y X, dist_comm Y (T X), dist_comm X (T X)] at hm
  have he : dist (T X) Y ≤ dist X Y + ε :=
    (dist_triangle _ (T Y) _).trans (add_le_add (hT.dist_eq ..).le hε)
  linarith only [hd, hm, pow_le_pow_left₀ dist_nonneg he 2]

end OAI.NumberTheory.ShaFiniteness.Blocks
