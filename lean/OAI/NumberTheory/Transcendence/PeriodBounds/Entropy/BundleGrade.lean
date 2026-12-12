module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.BundleSplit

/-!
# Grading simultaneous families

Again preserves closed convex constraints; need also that constants satisfy
the constraint.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter
open scoped unitInterval NNReal Topology

namespace Flow

variable {X : Type*} [MetricSpace X] [Space X] [CompleteSpace X]

theorem chord_dist (r : Ray X) (x : X) (s t : ℝ≥0) (a : I)
    (h : (a : ℝ) * s = t) :
    dist (chord x (r s) a) (r.flow t x) ≤ a * dist (r 0) x := by
  have ht : (t : ℝ) ≤ s := by rw [← h]; exact mul_le_of_le_one_left s.2 a.2.2
  have eq : r.flow t x = chord x (r.flow s x) a := by
    apply eq_chord
    · rw [dist_comm, r.dist_flow, r.dist_flow, ← mul_assoc, h]
    · rw [r.dist_flow_time, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht),
        r.dist_flow, ← h]
      exact le_of_eq (by ring)
  rw [eq]
  have := r.dist_flow_le s (r 0) x
  rw [r.flow_ray, zero_add] at this
  exact (dist_chord_tip ..).trans (mul_le_mul_of_nonneg_left this a.2.1)

theorem preserves_family {ι : Type*} {s : Set (ι → X)}
    (hc : IsClosed s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, ∀ t : I, (fun i => chord (x i) (y i) t) ∈ s)
    (r : Ray X) (hr : ∀ u, (fun _ => r u) ∈ s)
    (t : ℝ≥0) (x) (hx : x ∈ s) : r.flow t ∘ x ∈ s := by
  let a (n : ℕ) : I := ⟨1/(n+1 : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)⟩
  let u (n : ℕ) := (n+1) * t
  refine hc.mem_of_tendsto (f := fun n i => chord (x i) (r (u n)) (a n)) (b := atTop)
    (tendsto_pi_nhds.mpr fun i => ?_) (.of_forall fun n => hg x hx _ (hr _) _)
  have h : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have k := h.mul_const (dist (r 0) (x i))
  rw [zero_mul] at k
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg)
      (fun n => chord_dist r (x i) (u n) t (a n) (by simp [a,u]; field_simp))
      k)

end Flow

namespace Arena

variable [Digit] {A : Arena} {Q K : Type} [Alphabet Q] [Alphabet K]

theorem grade_preserves_family [Facts] {ι : Type*} [Finite ι] {s : Set (ι → A (Q × K))}
    (hc : IsClosed s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, ∀ t : I, (fun i => chord (x i) (y i) t) ∈ s)
    (hf : ∀ n, ∀ x ∈ s, A.flipPair n ∘ x ∈ s)
    (he : ∀ v, (fun _ => v) ∈ s)
    (x) (hx : x ∈ s) : grade ∘ x ∈ s := by
  apply hc.mem_of_tendsto (f := fun t => gradeStep t ∘ x) (tendsto_pi_nhds.mpr fun i =>
    tendsto_grade (x i))
  apply Eventually.of_forall
  intro t
  have h : raise t ∘ x ∈ s :=
    Flow.preserves_family hc hg (A.readRay Prod.fst) (fun _ => he _) t x hx
  have h' := split_preserves_family hc hg hf _ h
  let c : Ray (A K) :=
    { path := fun _ => A.anchor K 0
      speed := 0
      dist_eq := by simp }
  have cf (v) : c.flow t v = v :=
    (dist_eq_zero.mp ((c.dist_flow t v).trans (mul_zero _))).symm
  let r := (A.anchorLine Q).neg.pack c
  have e (z : A (Q × K)) : gradeStep t z = r.flow t (splitState (raise t z)) := by
    unfold gradeStep splitState
    rw [A.shift_def, Line.shift_neg]
    simp only [r, Ray.flow_pack, cf]
  have eq : gradeStep t ∘ x = r.flow t ∘ splitState ∘ raise t ∘ x := funext fun _ => e _
  rw [eq]
  exact Flow.preserves_family hc hg r (fun _ => he _) _ _ h'
