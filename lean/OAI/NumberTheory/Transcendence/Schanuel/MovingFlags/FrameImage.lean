module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Splitting

/-!
# Images of frames in a split filtration

For each frame, select the filtration steps prescribed by the column degrees and apply a
scalar multiple of the basis matrix. Once the scalar compensates for the growth of the matrix,
the image is independent of the choice of scalar. Combining the two images gives the length
and mapping laws for a profile.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}
variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace SplitFiltration

variable (s : SplitFiltration M S N) (m : Mode)

/-- FrameImage of a frame on one axis, with shade a. We will use this
at any a which is `Ready`, i.e., for which the matrix in the push
(and the analogous one using the inverse) has small entries. -/
def imageAt (F : Frame I (UltraGerm M.U ℂ)) (a : ℝ) : BoundedObject M I :=
  s.P I ⊔ (wire M (m.shade S a • F.mat)).push (s.rowsAt m F.degree)

/-- This panel is an imprint from some suitable shade. -/
structure FrameImage (F : Frame I (UltraGerm M.U ℂ)) (x : BoundedObject M I) : Prop where
  degree : ∀ i, F.degree i ≤ N
  atShade : ∃ a, m.Ready M.K S a F.basis ∧ x = s.imageAt m F a

variable {F : Frame I (UltraGerm M.U ℂ)} {G : Frame J (UltraGerm M.U ℂ)}
variable {a b : ℝ}

lemma reaches_mat {g : GL I (UltraGerm M.U ℂ)}
    (h : m.Ready M.K S a g) :
    (wire M (m.shade S a • g.val)).Reaches (s.P I) (s.W m I) := by
  apply RankAdjunction.Reaches.of_comp_right (wire M (m.shade S a • g⁻¹.val))
  · rw [← wire_mul h.2.1 h.2.2, Matrix.smul_mul, Matrix.mul_smul, Units.mul_inv, smul_smul,
      ← m.shade_add]
    exact s.sweep m I (add_pos h.1 h.1)
  · exact s.pushP h.2.1
  · exact s.pushW m h.2.1
  · exact s.pushW m h.2.2

variable {m}
variable {g : Matrix J I (UltraGerm M.U ℂ)}

/-- Conjugated arrow on rows, suitably shaded to make all intervening
matrices small. -/
lemma push_sandwich
    (h : m.Arrow M.K S F G g)
    (hd : ∀ j, G.degree j ≤ N)
    (ha : m.Ready M.K S a F.basis)
    (hb : m.Ready M.K S b G.basis) :
    (wire M (m.shade S b • G.coor)).push
      ((wire M g).push
        ((wire M (m.shade S a • F.mat)).push (s.rowsAt m F.degree))) ≤ s.rowsAt m G.degree := by
  rw [← RankAdjunction.comp_push, ← wire_mul hb.2.2 h.bound, ← RankAdjunction.comp_push,
    ← wire_mul (hb.2.2.mul h.bound) ha.2.1]
  refine s.pushRows m hd ((hb.2.2.mul h.bound).mul ha.2.1) ?_
  intro j i hij
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← m.shade_add,
    Matrix.smul_apply, smul_eq_mul]
  exact (h.noise j i hij).mul s.mid (m.shade_sub s.mid (add_pos ha.1 hb.1)).toMild

variable {s}
variable {x : BoundedObject M I} {y : BoundedObject M J}

namespace FrameImage

lemma bottom (hx : s.FrameImage m F x) : s.P I ≤ x := by
  obtain ⟨a,_,rfl⟩ := hx.atShade
  exact le_sup_left

lemma top (hx : s.FrameImage m F x) : x ≤ s.W m I := by
  obtain ⟨a,ha,rfl⟩ := hx.atShade
  unfold imageAt
  exact sup_le (s.leW ..) (((wire M _).push_mono (s.highRows ..)).trans (s.pushW m ha.2.1))

lemma image_invariant (hx : s.FrameImage m F x) : x.Maxwell := by
  obtain ⟨a,ha,rfl⟩ := hx.atShade
  exact (s.maxP I).sup ((s.maxRows m F.degree).push ha.2.1)

lemma same_size (hx : s.FrameImage m F x) :
    score.length x = score.length (s.rowsAt m F.degree) := by
  have gap : score.D x (s.P I) = score.D (s.rowsAt m F.degree) (s.P I) := by
    obtain ⟨a,ha,rfl⟩ := hx.atShade
    exact (s.reaches_mat m ha).gap (s.lowRows m hx.degree) (s.highRows ..)
  rw [score.gap hx.bottom, score.gap (s.lowRows m hx.degree), sub_left_inj] at gap
  exact gap

lemma recover (hx : s.FrameImage m F x) (ha : 0 < a) :
    s.P I ⊔ (shaft M I (m.shade S a)).push x = x :=
  (s.sweep m I ha).recover hx.bottom hx.top
    (hx.image_invariant _ (m.shade_sub s.mid ha))

lemma strip (hx : s.FrameImage m F x) (ha : 0 < a) {z : BoundedObject M I}
    (hz : z ≤ s.W m I)
    (h : (shaft M I (m.shade S a)).push z ≤ x) :
    z ≤ x :=
  (s.sweep m I ha).strip hx.bottom hx.top
    (hx.image_invariant _ (m.shade_sub s.mid ha)) hz h

lemma decode (hx : s.FrameImage m F x) (ha : m.Ready M.K S a F.basis)
    (he : x = s.imageAt m F a) {z : BoundedObject M I} (hz : z ≤ s.W m I)
    (h : (wire M (m.shade S a • F.coor)).push z ≤ s.rowsAt m F.degree) :
    z ≤ x := by
  have h' := (wire M (m.shade S a • F.mat)).push_mono h
  rw [← RankAdjunction.comp_push, ← wire_mul ha.2.1 ha.2.2, Matrix.smul_mul, Matrix.mul_smul,
    Frame.mat_mul_coor, smul_smul, ← m.shade_add] at h'
  apply hx.strip (add_pos ha.1 ha.1) hz
  rw [he]
  exact h'.trans le_sup_right

/-- Main arrow lemma for imprints. -/
lemma push_le (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) :
    (wire M g).push x ≤ y := by
  obtain ⟨a,ha,ea⟩ := hx.atShade
  obtain ⟨b,hb,eb⟩ := hy.atShade
  have high := ((wire M g).push_mono hx.top).trans (s.pushW m h.bound)
  rw [ea, imageAt, RankAdjunction.push_sup] at high ⊢
  exact sup_le
    ((s.pushP h.bound).trans hy.bottom)
    (hy.decode hb eb (le_sup_right.trans high) (s.push_sandwich h hy.degree ha hb))

lemma le (hx : s.FrameImage m F x) {G : Frame I (UltraGerm M.U ℂ)} {y : BoundedObject M I}
    (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G 1) : x ≤ y := by
  have h' := hx.push_le hy h
  rwa [wire_one, RankAdjunction.one_push] at h'

lemma eq (hx : s.FrameImage m F x) {y : BoundedObject M I}
    (hy : s.FrameImage m F y) : x = y :=
  (hx.le hy .one).antisymm (hy.le hx .one)

lemma eq_of_le (hx : s.FrameImage m F x) {G : Frame I (UltraGerm M.U ℂ)} {y : BoundedObject M I}
    (hy : s.FrameImage m G y) (h : x ≤ y) (hd : F.degree = G.degree) :
    x = y :=
  score.eq_of_le h (by rw [hx.same_size, hy.same_size, hd])

lemma push_eq (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) (hg : Onto g)
    (hs : ∃ a > (0 : ℝ), ∃ f : Matrix I J (UltraGerm M.U ℂ),
      g * f = m.shade S a • (1 : Matrix J J (UltraGerm M.U ℂ)) ∧ m.Arrow M.K S G F f) :
    (wire M g).push x = y := by
  refine (hx.push_le hy h).antisymm ?_
  obtain ⟨a,ha,f,e,hf⟩ := hs
  have hi := (wire M g).push_mono (hy.push_le hx hf)
  rw [← RankAdjunction.comp_push, ← wire_mul h.bound hf.bound, e] at hi
  have hp := (wire M g).push_mono hx.bottom
  rw [hg.repeat_push (s.maxwell _)] at hp
  exact (hy.recover ha).ge.trans (sup_le hp hi)

lemma pull_eq (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) (hg : Into g)
    (hs : ∃ a > (0 : ℝ), ∃ f : Matrix I J (UltraGerm M.U ℂ),
      f * g = m.shade S a • (1 : Matrix I I (UltraGerm M.U ℂ)) ∧ m.Arrow M.K S G F f) :
    (wire M g).pull y = x := by
  refine le_antisymm ?_ ((wire M g).adj.mp (hx.push_le hy h))
  obtain ⟨a,ha,f,e,hf⟩ := hs
  have hw := (wire M g).pull_mono hy.top
  rw [hg.repeat_pull (s.axis_maxwell _)] at hw
  have hi := ((wire M f).push_mono ((wire M g).counit y)).trans (hy.push_le hx hf)
  rw [← RankAdjunction.comp_push, ← wire_mul hf.bound h.bound, e] at hi
  exact hx.strip ha hw hi

end FrameImage

/-! ## Combined panel for a profile -/

variable (s) (d : WeightScale M.K) (m : Mode)

def individually (X : Profile M.U I) : BoundedObject M I := by
  classical
  exact if h : ∃ x, s.FrameImage m (m.scaled d X) x then h.choose else s.P I

def combine (X : Profile M.U I) : BoundedObject M I :=
  s.individually d active X ⊔ s.individually d dormant X

def total (X : Profile M.U I) : BoundedObject M I :=
  s.combine d X ⊓ (s.combine d X).bar

variable {d} {X : Profile M.U I} {Y : Profile M.U J}

lemma each (h : X.ScaledTame d S N) :
    s.FrameImage m (m.scaled d X) (s.individually d m X) := by
  obtain ⟨a,ha⟩ := (m.ready_scaled s.mid h).exists
  have he : ∃ x, s.FrameImage m (m.scaled d X) x :=
    ⟨_,m.degree_le h,a,ha,rfl⟩
  rw [individually, dite_eq_left he]
  exact he.choose_spec

lemma low_combine (h : X.ScaledTame d S N) : s.P I ≤ s.combine d X :=
  (s.each active h).bottom.trans le_sup_left

lemma high_combine (h : X.ScaledTame d S N) : s.combine d X ≤ s.B I :=
  sup_le ((s.each active h).top.trans (s.highW ..))
    ((s.each dormant h).top.trans (s.highW ..))

lemma high_bar (h : X.ScaledTame d S N) : (s.combine d X).bar ≤ s.B I :=
  (bar_mono (s.high_combine h)).trans_eq (s.barB I)

lemma low_total (h : X.ScaledTame d S N) : s.A I ≤ s.total d X :=
  (s.axesP I).inf.ge.trans (inf_le_inf (s.low_combine h) (bar_mono (s.low_combine h)))

lemma high_total (h : X.ScaledTame d S N) : s.total d X ≤ s.B I :=
  inf_le_left.trans (s.high_combine h)

lemma max_combine (h : X.ScaledTame d S N) : (s.combine d X).Maxwell :=
  (s.each active h).image_invariant.sup (s.each dormant h).image_invariant

lemma max_total (h : X.ScaledTame d S N) : (s.total d X).Maxwell :=
  (s.max_combine h).inf (maxwell_bar (s.max_combine h))

/-- Total degree cost on one side (before meeting the conjugate). -/
def loss (X : Profile M.U I) : ℝ :=
  (∑ i, (X.wt i : ℝ)) - X.degreeSum s.cost

lemma length_combine (h : X.ScaledTame d S N) :
    score.length (s.B I) - score.length (s.combine d X) =
      algebraMap ℝ _ (s.loss X) := by
  have inf := (s.axesW I).cross (s.each active h).bottom (s.each active h).top
    (s.each dormant h).bottom (s.each dormant h).top
  rw [← add_sub_add_right_eq_sub (score.length (s.B I)) (score.length (s.combine d X))
    (score.length (s.P I)), combine]
  rw [show score.length (s.B I) + score.length (s.P I) =
      score.length (s.W active I) + score.length (s.W dormant I) by
        rw [← score.valn (s.W active I), (s.axesW I).inf, (s.axesW I).sup]]
  rw [← inf, score.valn, (s.each active h).same_size, (s.each dormant h).same_size,
    add_sub_add_comm, lengthRows, lengthRows, ← Finset.sum_add_distrib]
  rw [loss, Profile.degreeSum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change s.toll active (X.act.degree i) + s.toll dormant (X.dorm.degree i) = _
  rw [s.active_cost (h.act_le i), s.dormant_cost (h.dorm_le i), ← map_add]
  congr 1
  abel

lemma length_total (h : X.ScaledTame d S N) :
    score.length (s.B I) - score.length (s.total d X) =
      algebraMap ℝ _ (2 * s.loss X) := by
  have sup : s.combine d X ⊔ (s.combine d X).bar = s.B I :=
    (sup_le (s.high_combine h) (s.high_bar h)).antisymm
      ((s.axesP I).sup.ge.trans (sup_le_sup (s.low_combine h) (bar_mono (s.low_combine h))))
  rw [two_mul, map_add, ← s.length_combine h, total,
    ← add_sub_add_right_eq_sub _ _ (score.length (s.B I)), ← sup,
    add_comm (score.length (_ ⊓ _)), score.valn, bar_length, add_sub_add_comm]

lemma total_zero (h : X.ScaledTame d S N) (h0 : s.loss X = 0) :
    s.total d X = s.B I := by
  apply score.eq_of_le (s.high_total h)
  rw [← sub_nonpos, s.length_total h, h0, mul_zero, map_zero]

/-! ## Morphisms -/

section Hom

variable {z : Matrix J I (UltraGerm M.U ℤ)}
local notation "φ" => d.turn X.wt Y.wt (z.map (glow M.U))

lemma push_total_le
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.ScaledArrow d S Y z) (hr : RealEntries φ) :
    (wire M φ).push (s.total d X) ≤ s.total d Y := by
  have hc : (wire M φ).push (s.combine d X) ≤ s.combine d Y := by
    rw [combine, combine, RankAdjunction.push_sup]
    exact sup_le_sup
      ((s.each active hX).push_le (s.each active hY) (active.arrow_scaled s.mid h))
      ((s.each dormant hX).push_le (s.each dormant hY) (dormant.arrow_scaled s.mid h))
  unfold total
  refine le_inf (((wire M φ).push_mono inf_le_left).trans hc)
    (((wire M φ).push_mono inf_le_right).trans ?_)
  rw [bar_push hr]
  exact bar_mono hc

lemma push_total
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.Surj M.K S Y z) (hr : RealEntries φ) :
    (wire M φ).push (s.total d X) = s.total d Y := by
  have ha := h.toArrow.dial d
  have ho : Onto φ := by
    obtain ⟨a,_,f,e,hf⟩ := dormant.section_scaled s.mid d h
    rw [shade, one_smul] at e
    exact ⟨ha.bound,f,hf.bound,e⟩
  have hc : (wire M φ).push (s.combine d X) = s.combine d Y := by
    have he (m : Mode) := (s.each m hX).push_eq (s.each m hY)
      (m.arrow_scaled s.mid ha) ho (m.section_scaled s.mid d h)
    rw [combine, RankAdjunction.push_sup, he, he]
    rfl
  have hm := (s.axesP I).map_inf (wire M φ).push_mono (wire M φ).push_sup
    (by
      rw [ho.repeat_push s.foot_maxwell, ho.repeat_push (s.maxwell 0),
        bar_push hr, ho.repeat_push (s.maxwell N)]
      exact s.axesP J)
    (s.low_combine hX) (s.high_combine hX) (bar_mono (s.low_combine hX)) (s.high_bar hX)
  rw [total, total, hm, bar_push hr, hc]

lemma pull_total
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.Inj M.K S Y z) (hr : RealEntries φ) :
    (wire M φ).pull (s.total d Y) = s.total d X := by
  have ha := h.toArrow.dial d
  have hi : Into φ := by
    obtain ⟨a,_,f,e,hf⟩ := dormant.retract_scaled s.mid d h
    rw [shade, one_smul] at e
    exact ⟨ha.bound,f,hf.bound,e⟩
  have hc : (wire M φ).pull (s.combine d Y) = s.combine d X := by
    have he (m : Mode) := (s.each m hX).pull_eq (s.each m hY)
      (m.arrow_scaled s.mid ha) hi (m.retract_scaled s.mid d h)
    have hm := (s.axesW J).map_sup (wire M φ).pull_mono (wire M φ).pull_inf
      (by
        rw [hi.repeat_pull (s.maxwell N), hi.repeat_pull (s.maxwell 0),
          hi.repeat_pull (s.axis_maxwell active), hi.repeat_pull (s.axis_maxwell dormant)]
        exact s.axesW I)
      (s.each active hY).bottom (s.each active hY).top
      (s.each dormant hY).bottom (s.each dormant hY).top
    rw [combine, combine, hm, he, he]
  rw [total, total, RankAdjunction.pull_inf, pull_bar hr, hc]

end Hom

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
