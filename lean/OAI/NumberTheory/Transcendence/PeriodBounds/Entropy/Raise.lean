module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Raise/grade interaction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

variable {A : Arena} {Q K : Type}

lemma raise_add (s t : ℝ≥0) (x : A (Q × K)) :
    raise (s+t) x = raise t (raise s x) := by
  have := A.alphabet x
  exact (A.readRay Prod.fst).flow_add s t x

lemma raise_contract (s : ℝ≥0) (x y : A (Q × K)) :
    dist (raise s x) (raise s y) ≤ dist x y := by
  have := A.alphabet x
  exact (A.readRay Prod.fst).dist_flow_le s x y

lemma raise_continuous (s : ℝ≥0) : Continuous (raise s : A (Q × K) → _) :=
  (LipschitzWith.of_dist_le_mul (K := 1)
    (by simpa using raise_contract (A := A) (Q := Q) (K := K) s)).continuous

lemma grade_raise_of
    (ok_raise_pack : ∀ (q : A Q) (k : A K) (s : ℝ≥0),
      raise s (q ⊠ k) = A.shift q s ⊠ k)
    (ok_tendsto_grade : ∀ x : A (Q × K), Tendsto (fun s => gradeStep s x) atTop (𝓝 (grade x)))
    (x : A (Q × K)) (s : ℝ≥0) :
    grade (raise s x) = raise s (grade x) := by
  have ht : Tendsto (fun t => s + t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left (by positivity)) tendsto_id
  refine tendsto_nhds_unique (ok_tendsto_grade _) (((raise_continuous s).continuousAt.tendsto.comp
    ((ok_tendsto_grade x).comp ht)).congr' ?_)
  refine Eventually.of_forall fun t => ?_
  change raise s (gradeStep (s+t) x) = gradeStep t (raise s x)
  rw [gradeStep, gradeStep, ok_raise_pack, shift_shift, raise_add, NNReal.coe_add,
    neg_add_rev, add_assoc, neg_add_cancel, add_zero]

lemma grade_raise [GradeLaw] (x : A (Q × K)) (s : ℝ≥0) :
    grade (raise s x) = raise s (grade x) :=
  grade_raise_of raise_pack tendsto_grade x s

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
