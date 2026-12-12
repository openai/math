module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.GradeBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientDigitBand
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient

/-!
# Grading on the backdrop
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace DigitBand
variable [Digit] {A : Arena} {ι κ : Type}

/-- Projection to the left register by grading. -/
def q (B : DigitBand (ι ⊕ κ)) (x : A (Labels B)) := Arena.gradeQ B.divide.toEquiv x

/-- Projection to the right register by grading. -/
def k (B : DigitBand (ι ⊕ κ)) (x : A (Labels B)) := Arena.gradeK B.divide.toEquiv x

variable [Arena.Facts]

variable (B : DigitBand (ι ⊕ κ))

lemma q_stitch (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    B.q (B.stitch x y) = x := Arena.gradeQ_pack ..

lemma Parts.q_splice_rows {B L H : DigitBand (ι ⊕ κ)} (p : B.Parts L H)
    (x : A (Labels L)) (y : A (Labels H)) :
    B.q (p.splice x y) = p.inl.splice (L.q x) (H.q y) :=
  p.cross_stitch.symm.gradeQ ..

lemma k_stitch (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    B.k (B.stitch x y) = y := Arena.gradeK_pack ..

lemma Parts.k_splice_rows {B L H : DigitBand (ι ⊕ κ)} (p : B.Parts L H)
    (x : A (Labels L)) (y : A (Labels H)) :
    B.k (p.splice x y) = p.inr.splice (L.k x) (H.k y) :=
  p.cross_stitch.symm.gradeK ..

variable [Finite ι] [Finite κ]

lemma q_step (t : Therm) (j : ℤ) : B.q (B.step A t j) = (B.pull Sum.inl).step A t j := by
  rw [B.step_stitch, q_stitch]

lemma q_anchor (s : ℝ) : B.q (A.anchor _ s) = A.anchor _ s := Arena.gradeQ_anchor ..

lemma q_grow (t : Therm) {B C : DigitBand (ι ⊕ κ)} (h : C ≤ B) (x : A (Labels C)) :
    B.q (grow t h x) = grow t (pull_mono Sum.inl h) (C.q x) := by
  rw [grow, Parts.q_splice_rows, Parts.q_splice_rows, q_anchor, q_anchor]; rfl

lemma k_step (t : Therm) (j : ℤ) : B.k (B.step A t j) = (B.pull Sum.inr).step A t j := by
  rw [B.step_stitch, k_stitch]

lemma k_anchor (s : ℝ) : B.k (A.anchor _ s) = A.anchor _ s := Arena.gradeK_anchor ..

lemma k_grow (t : Therm) {B C : DigitBand (ι ⊕ κ)} (h : C ≤ B) (x : A (Labels C)) :
    B.k (grow t h x) = grow t (pull_mono Sum.inr h) (C.k x) := by
  rw [grow, Parts.k_splice_rows, Parts.k_splice_rows, k_anchor, k_anchor]; rfl

lemma len_pair (t : Therm) (x : A (Labels B)) :
    (B.pull Sum.inl).len t (B.q x) + (B.pull Sum.inr).len t (B.k x) = B.len t x := by
  rw [len, len, len, B.step_stitch, length_stitch, sub_add_sub_comm,
    q, k, Arena.grade_length]

end DigitBand

namespace AmbientSpace

section
variable [Arena.Facts] [Digit] {A : Arena} {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

lemma Holds.gradeQ {f : Series A (ι ⊕ κ)} {x : AmbientSpace A t (ι ⊕ κ)}
    (h : Holds f x) : Holds (fun n => (radial n).q (f n)) x.gradeQ := by
  let g : Series A ι := fun n => (radial n).q (x.rep n)
  change Holds _ (AmbientSpace.form t g)
  refine (holds_form ?_).congr_dist ?_
  · obtain ⟨M,b⟩ := (holds_rep x).near
    refine ⟨M,b.mono fun n d => ?_⟩
    change Dist.dist ((radial n).q (x.rep n)) (((radial n).pull Sum.inl).step A t 0) ≤ _
    rw [← DigitBand.q_step]
    exact (Arena.dist_gradeQ ..).trans d
  · exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => Arena.dist_gradeQ (radial n).divide.toEquiv (x.rep n) (f n))
      ((holds_rep x).zero h)

lemma Holds.gradeK {f : Series A (ι ⊕ κ)} {x : AmbientSpace A t (ι ⊕ κ)}
    (h : Holds f x) : Holds (fun n => (radial n).k (f n)) x.gradeK := by
  let g : Series A κ := fun n => (radial n).k (x.rep n)
  change Holds _ (AmbientSpace.form t g)
  refine (holds_form ?_).congr_dist ?_
  · obtain ⟨M,b⟩ := (holds_rep x).near
    refine ⟨M,b.mono fun n d => ?_⟩
    change Dist.dist ((radial n).k (x.rep n)) (((radial n).pull Sum.inr).step A t 0) ≤ _
    rw [← DigitBand.k_step]
    exact (Arena.dist_gradeK ..).trans d
  · exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => Arena.dist_gradeK (radial n).divide.toEquiv (x.rep n) (f n))
      ((holds_rep x).zero h)

lemma lipschitz_gradeQ : LipschitzWith 1 (gradeQ : AmbientSpace A t (ι ⊕ κ) → _) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact le_of_tendsto_of_tendsto' ((holds_rep x).gradeQ.dist (holds_rep y).gradeQ)
      ((holds_rep x).dist (holds_rep y)) fun n =>
        Arena.dist_gradeQ (radial n).divide.toEquiv (x.rep n) (y.rep n)

lemma lipschitz_gradeK : LipschitzWith 1 (gradeK : AmbientSpace A t (ι ⊕ κ) → _) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact le_of_tendsto_of_tendsto' ((holds_rep x).gradeK.dist (holds_rep y).gradeK)
      ((holds_rep x).dist (holds_rep y)) fun n =>
        Arena.dist_gradeK (radial n).divide.toEquiv (x.rep n) (y.rep n)

end

namespace Grading

variable [Arena.Facts] [AmbientFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

omit [AmbientFacts] [A.FlagInterpolation] [A.Fold] in
lemma sq_grade (x y : AmbientSpace A t (ι ⊕ κ)) :
    dist x.gradeQ y.gradeQ ^ 2 + dist x.gradeK y.gradeK ^ 2 ≤ dist x y ^ 2 := by
  have a := holds_rep x
  have b := holds_rep y
  exact le_of_tendsto_of_tendsto'
    (((a.gradeQ.dist b.gradeQ).pow 2).add ((a.gradeK.dist b.gradeK).pow 2))
    ((a.dist b).pow 2)
    fun n => Arena.dist_grade (radial n).divide.toEquiv (x.rep n) (y.rep n)

lemma gradeQ_embed (B : DigitBand (ι ⊕ κ)) (x : A (Labels B)) :
    (embed t x).gradeQ = embed t (Arena.gradeQ B.divide.toEquiv x) := by
  change _ = embed t (B.q x)
  refine (holds_rho (embed_lives x)).gradeQ.unique
    ((holds_rho (embed_lives (B.q x))).congr ?_)
  filter_upwards [B.eventually_radial.filter_mono filt_le] with n hn
  have l : B.pull Sum.inl ≤ radial n := DigitBand.pull_mono _ hn
  rw [rho, rho, restrict_ge_embed l, restrict_ge_embed hn, DigitBand.q_grow]; rfl

lemma gradeQ_lives {x : AmbientSpace A t (ι ⊕ κ)} (h : x.Lives) : x.gradeQ.Lives := by
  refine body_ambient.closed.mem_of_tendsto
    ((lipschitz_gradeQ.continuous.tendsto _).comp (tendsto_rho h)) (.of_forall fun n => ?_)
  rw [Function.comp_apply, gradeQ_embed]; exact embed_lives _

lemma gradeK_embed (B : DigitBand (ι ⊕ κ)) (x : A (Labels B)) :
    (embed t x).gradeK = embed t (Arena.gradeK B.divide.toEquiv x) := by
  change _ = embed t (B.k x)
  refine (holds_rho (embed_lives x)).gradeK.unique
    ((holds_rho (embed_lives (B.k x))).congr ?_)
  filter_upwards [B.eventually_radial.filter_mono filt_le] with n hn
  have l : B.pull Sum.inr ≤ radial n := DigitBand.pull_mono _ hn
  rw [rho, rho, restrict_ge_embed l, restrict_ge_embed hn, DigitBand.k_grow]; rfl

lemma gradeK_lives {x : AmbientSpace A t (ι ⊕ κ)} (h : x.Lives) : x.gradeK.Lives := by
  refine body_ambient.closed.mem_of_tendsto
    ((lipschitz_gradeK.continuous.tendsto _).comp (tendsto_rho h)) (.of_forall fun n => ?_)
  rw [Function.comp_apply, gradeK_embed]; exact embed_lives _

end Grading

theorem GradeBaseLaw.of_prerequisites [Arena.Facts] [AmbientFacts] : GradeBaseLaw where
  sq_grade := Grading.sq_grade
  gradeQ_embed := Grading.gradeQ_embed
  gradeQ_lives := Grading.gradeQ_lives
  gradeK_embed := Grading.gradeK_embed
  gradeK_lives := Grading.gradeK_lives

end AmbientSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
