module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tick
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Claims
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionSlide

/-!
# Integral digit shifts via baker implementation then balancing cancellation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

section
variable [Digit] {ι : Type} [DecidableEq ι]

lemma tickDiag_zero : tickDiag (0 : ι → ℤ) = 1 := by
  ext
  simp [tickDiag, Matrix.diagonal_apply, Matrix.one_apply]

lemma tickDiag_append {κ : Type} [DecidableEq κ] (c : ι → ℤ) (d : κ → ℤ) :
    tickDiag (Sum.elim c d) = Matrix.fromBlocks (tickDiag c) 0 0 (tickDiag d) := by
  ext (_|_) (_|_) <;> simp [tickDiag, Matrix.diagonal_apply]

variable [Fintype ι]

lemma tickDiag_add (c d : ι → ℤ) :
    tickDiag (c+d) = tickDiag c * tickDiag d := by
  simp [tickDiag, Matrix.diagonal_mul_diagonal, tick_add]

lemma tickDiag_det (c : ι → ℤ) : (tickDiag c).det ≠ 0 := by
  rw [tickDiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => tick_ne _

end

namespace BakeAux

open AmbientSpace (embed dist_embed embed_lives embed_grow restrict_lim restrict_le_embed)

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

def Good (A : Arena) (t : Therm) (c : ι → ℤ) : Prop :=
  ∀ (B : DigitBand ι) (x : StateSpace A t ι),
    (x.act (tickDiag c)).restrict (B.shift c) = run (B.slide c).toEquiv (x.restrict B)

variable {c d : ι → ℤ}

lemma good_iff_along :
    Good A t c ↔
      ∀ {B C : DigitBand ι} (h : C = B.shift c) (x : StateSpace A t ι),
        (x.act (tickDiag c)).restrict C = run (DigitBand.along c h) (x.restrict B) :=
  ⟨fun g _ _ h x => by cases h; exact g _ _, fun g _ _ => g rfl _⟩

variable [A.FlagInterpolation] [A.Fold]

lemma good_zero [GLBase] : Good A t (0 : ι → ℤ) := by
  refine good_iff_along.2 ?_
  intro B C h x
  obtain rfl : B = C := B.shift_zero.symm.trans h.symm
  rw [tickDiag_zero, GLBase.act_one, DigitBand.along_zero, run_id]

lemma Good.add [GLBase] (gc : Good A t c) (gd : Good A t d) :
    Good A t (c+d) := by
  refine good_iff_along.2 ?_
  intro B C h x
  have m : tickDiag (c+d) = tickDiag d * tickDiag c := by rw [add_comm, tickDiag_add]
  rw [m, GLBase.act_mul (tickDiag_det _) (tickDiag_det _)]
  have h' := h.trans (B.shift_add c d)
  rw [DigitBand.along_add c rfl h' h, run_seq, good_iff_along.1 gd h',
    good_iff_along.1 gc rfl]

section
variable [AmbientSpace.AmbientFacts] [CoreLaw]

lemma good_iff_stage [Arena.Facts] :
    Good A t c ↔
      ∀ (x : StateSpace A t ι) {B : DigitBand ι} (y : A (Labels B)),
        dist (embed t (run (B.slide c).toEquiv y)) (x.act (tickDiag c)).val =
          dist (embed t y) x.val := by
  constructor
  · intro g x B y
    refine tendsto_nhds_unique
      (tendsto_const_nhds.dist ((tendsto_restrict (x.act (tickDiag c))).comp
        (DigitBand.tendsto_shift c)))
      ((tendsto_const_nhds.dist (tendsto_restrict x)).congr' ?_)
    filter_upwards [eventually_ge_atTop B] with C h
    rw [Function.comp_apply, g, ← embed_grow h y, dist_embed,
      ← embed_grow (LabelChart.shift_le c h), ← LabelChart.grow_slide,
      dist_embed, dist_run]
  · intro hg B x
    have lim : Tendsto (fun C => embed t (run (C.slide c).toEquiv (x.restrict C)))
        atTop (𝓝 (x.act (tickDiag c)).val) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [hg x] using tendsto_iff_dist_tendsto_zero.mp (tendsto_restrict x)
    refine tendsto_nhds_unique
      (restrict_lim _ (lives _) lim (.of_forall fun _ => embed_lives _))
      (((isometry_run _).continuous.continuousAt.tendsto.comp
        (restrict_lim B (lives x) (tendsto_restrict x)
          (.of_forall fun _ => embed_lives _))).congr' ?_)
    filter_upwards [eventually_ge_atTop B] with C h
    rw [Function.comp_apply, restrict_le_embed h,
      restrict_le_embed (LabelChart.shift_le c h), DigitBand.crop_slide]

lemma good_pair [Arena.Facts] [BakerFacts] [RunLaw] (i j : ι)
    (hi : c i = 1) (hj : c j = -1) (hk : ∀ k, k ≠ i → k ≠ j → c k = 0) :
    Good A t c := by
  obtain ⟨det, K, s, ex⟩ := BakerLaw.baker c i j hi hj hk
  choose p hp using ex
  have hb : BatchCode (tickDiag c) p := ⟨K, fun n => (hp n).1⟩
  refine good_iff_stage.2 ?_
  intro x B y
  refine tendsto_nhds_unique
    (tendsto_const_nhds.dist (implement det hb x))
    ((tendsto_const_nhds.dist (tendsto_rho x)).congr' ?_)
  filter_upwards [B.eventually_radial, (B.shift c).eventually_radial] with n h h'
  rw [← embed_grow h y, dist_embed, ← embed_grow h',
    ← (hp n).2.2.stage t h h', dist_embed, dist_run]

end

lemma good_first [Arena.Facts] [TensorFacts] [GLBase] (e : Unit → ℤ)
    (hg : Good A t (Sum.elim c e)) :
    Good A t c := by
  intro B x
  let D := B.append (radial (ι := Unit) 0)
  let y : StateSpace A t Unit := Classical.ofNonempty
  have h := hg D (x.tensor y)
  rw [tickDiag_append, GLBase.act_tensor (tickDiag_det _) (tickDiag_det _),
    restrict_tensor, restrict_tensor, DigitBand.slide_stitch] at h
  have h' := congrArg (Arena.gradeQ (D.shift (Sum.elim c e)).divide.toEquiv) h
  erw [DigitBand.stitch, DigitBand.stitch, Arena.gradeQ_pack, Arena.gradeQ_pack] at h'
  exact h'

variable [Arena.Facts] [BakerFacts] [AmbientSpace.AmbientFacts] [CoreLaw]
    [TensorFacts] [RunLaw] [GLBase]

lemma good_single (i : ι) (n : ℤ) : Good A t (Pi.single i n) := by
  induction n using Int.induction_on with
  | zero => rw [Pi.single_zero]; exact good_zero
  | succ n h =>
    rw [Pi.single_add]
    refine h.add (good_first (fun _ => -1)
      (good_pair (.inl i) (.inr ()) (by simp) rfl ?_))
    rintro (_|_) <;> simp +contextual
  | pred n h =>
    rw [sub_eq_add_neg, Pi.single_add]
    refine h.add (good_first (fun _ => 1)
      (good_pair (.inr ()) (.inl i) rfl (by simp) ?_))
    rintro (_|_) <;> simp +contextual

lemma good_all (c : ι → ℤ) : Good A t c := by
  rw [← Finset.univ_sum_single c]
  exact Finset.sum_induction _ _ (fun _ _ => Good.add) good_zero (fun _ _ => good_single _ _)

lemma steps (c : ι → ℤ) (x : StateSpace A t ι) (d : ι → ℤ) :
    dist (x.act (tickDiag c)).val (AmbientSpace.steps A t (d+c)) =
      dist x.val (AmbientSpace.steps A t d) := by
  let B : DigitBand ι := fun i => Region.point (d i)
  rw [AmbientSpace.steps_embed (B := B) d (fun _ => le_rfl) (fun _ => le_rfl),
    AmbientSpace.steps_embed (B := B.shift c) (d+c) (fun _ => le_rfl) (fun _ => le_rfl),
    ← DigitBand.steps_shift, dist_comm,
    good_iff_stage.1 (good_all c), dist_comm]

end BakeAux

theorem TickFacts.of_prerequisites [Arena.Facts] [BakerFacts] [AmbientSpace.AmbientFacts] [CoreLaw]
    [TensorFacts] [RunLaw] [GLBase] : TickFacts where
  restrict_ticks c := BakeAux.good_all c
  ticks_step := BakeAux.steps
  dist_stage c := BakeAux.good_iff_stage.1 (BakeAux.good_all c)

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
