module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.HeatStep
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.Through
import OAI.NumberTheory.Langlands.GradeSeq.TestChain
import Mathlib.Tactic.FieldSimp

/-!
# The Hermite Step

Two measured comparisons to anchors control transfer of warmth.
Then exactly add handle, then negative auxiliary tag. The resulting
transport (exact from a family to some point, now known close to the
desired output) tests nonnegatively. Remove scratch and vertical from
the desired output before sending the error to zero.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom

noncomputable section
open _root_.Filter _root_.Topology

lemma one_le_count (C : Canvas) : 1 ≤ count C := by simp [count]
lemma count_pos (C : Canvas) : 0 < count C := lt_of_lt_of_le one_pos (one_le_count C)

def error (l A : ℝ) : ℝ :=
  Real.sqrt (A⁻¹ * (5*l + 3))

lemma error_limit (l : ℝ) : Tendsto (error l) atTop (𝓝 0) := by
  unfold error
  simpa using (tendsto_inv_atTop_zero.mul_const (5*l + 3)).sqrt

lemma heat_dist {l A : ℝ} (hA : 1 ≤ A) {X : Type} [MetricSpace X] [CAT0 X]
    {x y z : X} (lo : A^2 * l - 2*A*(l-1) - 1 ≤ dist x y ^ 2)
    (near : dist x z ^ 2 ≤ l)
    (far : dist z y ^ 2 ≤ A^2 * l - 2*A*(2*l - 1) + 8*l) :
    dist (interp x y A⁻¹) z ≤ error l A := by
  rw [dist_comm] at far
  have pos : 0 < A := by positivity
  have h : 0 ≤ A⁻¹ := by positivity
  have h' : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  apply Real.le_sqrt_of_sq_le
  refine (dist_interp_sq_le x y z h h').trans ?_
  have t := sub_nonneg.mpr h'
  refine (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left near t)
    (mul_le_mul_of_nonneg_left far h))
    (mul_le_mul_of_nonneg_left lo (mul_nonneg h t))).trans ?_
  refine le_trans (le_of_eq ?_) (sub_le_self _ (sq_nonneg A⁻¹))
  field_simp
  ring

lemma add_short {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] (x y z : X) :
    dist (coneAdd x z) (coneAdd y z) ≤ dist x y := by simpa using dist_coneAdd_le x z y z

variable {I : Type} {U : UFrame I} {C : Canvas}
  {b e : I → PosReal} {S : GradeSeq.{0, 0} U}

lemma links_grade (S : GradeSeq.{0, 0} U) (D : WidthDiv U b e) :
    Links (GradeRel S D) where
  add h k p := GradeSeq.Grades.coneAdd h k (p ()).symm
  translate h k k' p := GradeSeq.Grades.translate h k k' (p ())

namespace Step
variable {x : (S.win b).Flags} {y : (S.win e).Flags} {A : ℝ} (d : Step C S x y A)

def start (p : d.B.Path) :=
  warm (dilate d.L (S.vertical d.w)) ((d.u p).plus C.auxIn)
    ((d.u p).ker (d.T p)) ((d.u p).thread (d.c p))

def finish (p : d.B.Path) :=
  warm (dilate d.L (S.vertical d.w)) ((d.u p).plus C.auxIn)
    ((d.u p).ker (d.T p)) ((d.u p).probe (d.c p))

def r (C : Canvas) := (count C)⁻¹

def start' :=
  warm (dilate d.L (S.vertical d.v)) (d.t.plus C.auxIn)
    (dilate (1 - r C) (d.t.plus C.auxIn)) (dilate (r C) (d.t.plus C.auxTag))

def finish' :=
  warm (dilate d.L (S.vertical d.v)) (d.t.plus C.auxIn)
    (dilate (1 - r C) (d.t.plus C.auxIn)) (dilate (r C) d.t.basic)

lemma r_pos (C : Canvas) : 0 < r C := inv_pos.mpr (count_pos _)
lemma r_one (C : Canvas) : r C ≤ 1 := inv_le_one_of_one_le₀ (one_le_count _)

lemma through (p) : (d.u p).Through (d.start p) (d.finish p) :=
  through_left _ (d.level_u p) _ _ (d.split_c p)

lemma through' : d.t.Through d.start' d.finish' :=
  through_right _ d.level_t _ (r_pos _).le (r_one _)

lemma test_finish (p : d.B.Path) : 0 ≤ S.test d.D₁ x (d.finish p) := by
  apply le_trans _ (S.test_coneAdd ..)
  refine add_nonneg (le_trans (add_nonneg ?_ ?_) (S.test_coneAdd ..)) (d.test_probe p)
  · rw [S.test_dilate _ _ _ d.nonneg, S.test_vertical _ d.huge₁, mul_zero]
  · exact le_trans (add_nonneg (d.test_plus p) (d.test_ker p)) (S.test_coneAdd ..)

end Step

variable [U.CI] [CutRepAPI]

lemma links_flow {B : Batch U} (F : S.Flow b e B) : Links (FlowRel F) where
  add := GradeSeq.Flow.Carries.coneAdd
  translate := GradeSeq.Flow.Carries.translate

namespace Step
variable {x : (S.win b).Flags} {y : (S.win e).Flags} {A : ℝ} (d : Step C S x y A)

lemma internal_start : (S.win d.w).Internal d.start := by
  have k : (S.win d.w).Internal (fun p ↦ (d.u p).ker (d.T p)) := by
    simp_rw [← fun p ↦ ((d.u p).fold_ker (d.T p)).eq]
    exact ((d.moves.plus _).1.coneAdd d.filler).coneAdd (d.moves.minus _).1
  exact ((CutSeq.Internal.const _).coneAdd ((d.moves.plus C.auxIn).1.coneAdd k)).coneAdd d.thread

lemma carries_near :
    d.F.Carries
      (fun p ↦ coneAdd (dilate d.L (S.vertical d.w)) ((d.u p).stencil (d.P p)))
      (coneAdd (dilate d.L (S.vertical d.v)) (d.t.stencil d.Q)) :=
  (d.F.carries_vertical.dilate _).coneAdd d.stencil fun p ↦ by
    rw [pairing_dilate _ _ d.nonneg, (d.level_u p).stencil, pairing_dilate _ _ d.nonneg,
      d.level_t.stencil]

lemma carries_far (h : 0 ≤ A) :
    d.F.Carries
      (fun p ↦ coneAdd (dilate d.L (S.vertical d.w)) (dilate A ((d.u p).plus C.auxIn)))
      (coneAdd (dilate d.L (S.vertical d.v)) (dilate A (d.t.plus C.auxIn))) :=
  (d.F.carries_vertical.dilate _).coneAdd
    (GradeSeq.Flow.Carries.dilate (d.moves.plus C.auxIn) _) fun p ↦ by
      simp_rw [pairing_dilate _ _ d.nonneg, pairing_dilate_right _ _ h]
      rw [(d.level_u p).axis.left, d.level_t.axis.left]

lemma carries_start (hA : 1 ≤ A) :
    ∃ z, d.F.Carries d.start z ∧ dist z d.start' ≤ error (count C) A + error (count C) A := by
  obtain ⟨z, h⟩ : ∃ z, d.F.Carries d.start z := ⟨_, d.internal_start, rfl⟩
  have hz := heat_dist hA d.boils_t.2
    (d.carries_near.dist_sq_le h fun p ↦ (d.boils_u p).near)
    (h.dist_sq_le (d.carries_far (zero_le_one.trans hA)) fun p ↦ (d.boils_u p).far)
  exact ⟨z, h, (dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le hz)
    (heat_dist hA d.boils_t.2 d.boils_t.1.near d.boils_t.1.far))⟩

lemma carries_finish (hA : 1 ≤ A) :
    ∃ z, d.F.Carries d.finish z ∧ dist z d.finish' ≤ error (count C) A + error (count C) A := by
  obtain ⟨_, h, e⟩ := d.carries_start hA
  rw [← funext (fun p ↦ (d.through p).eq), ← d.through'.eq]
  have handle := d.moves.handle (links_flow _)
  exact ⟨_, (h.translate handle (d.moves.minus C.tag)
    (fun p ↦ (d.through p).tag) d.through'.tag.opp).translate
    (d.moves.minus C.auxTag) handle (fun p ↦ (d.through p).back) d.through'.back.opp,
    ((add_short ..).trans (add_short ..)).trans e⟩

lemma test_finish' (hA : 1 ≤ A) (K : WidthDiv U b d.v) :
    -(error (count C) A + error (count C) A) * dist x 0 ≤ S.test K x d.finish' := by
  obtain ⟨z, h, e⟩ := d.carries_finish hA
  have t := h.le_test d.D₂ K d.huge₁ d.test_finish
  have hsub := (le_abs_self _).trans ((S.test_dist K x z d.finish').trans
    (mul_le_mul_of_nonneg_right e dist_nonneg))
  rw [neg_mul]
  linarith only [hsub, t]

include d in
lemma bound (hA : 1 ≤ A) (D : WidthDiv U b e) :
    -(error (count C) A + error (count C) A) * dist x 0 ≤ r C * S.test D x y := by
  let K := d.D₁.thenDo d.D₂
  rw [← S.test_dilate _ _ _ (r_pos C).le]
  apply le_trans _ ((d.grades.dilate _).test_vertical_le K D
    (d.huge₁.thenDo_left _) d.huge₃ x d.L)
  rw [← d.t.strip_right d.level_t _ (r_one C)]
  apply le_trans _ (S.test_coneAdd ..)
  apply le_add_of_le_of_nonneg (d.test_finish' hA K)
  have h : 0 ≤ 1 + (1 - r C) := add_nonneg zero_le_one (sub_nonneg.mpr (r_one C))
  rw [S.test_dilate _ _ _ h]
  exact mul_nonneg h (GradeSeq.Flow.Carries.le_test d.D₂ K (d.moves.minus C.auxIn)
    d.huge₁ d.test_minus)

end Step

lemma test (D : WidthDiv U b e) (x : (S.win b).Flags) (y : (S.win e).Flags)
    (h : ∀ A : ℝ, 1 ≤ A → Nonempty (Step C S x y A)) :
    0 ≤ S.test D x y := by
  apply nonneg_of_mul_nonneg_right _ (Step.r_pos C)
  let l := count C
  have t : Tendsto (fun A ↦ -(error l A + error l A) * dist x 0) atTop (𝓝 0) := by
    simpa using ((error_limit l).add (error_limit l)).neg.mul_const (dist x 0)
  refine le_of_tendsto t ((eventually_ge_atTop 1).mono fun A hA ↦ ?_)
  obtain ⟨d⟩ := h A hA
  exact d.bound hA D

public theorem stepAPI_of : StepAPI where
  test _ _ _ _ := test
  grade := loomAPI.routes (links_grade _ _)
  flow := loomAPI.routes (links_flow _)

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
