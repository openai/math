module

public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Decoding

/-!
# Lattice corrections and the center of readings

A lattice code has separated corrections on each fiber of a reading.
The correction and the reading jointly determine a second statistic.
A conditional entropy estimate bounds the distance from the center of
the loop of readings to the state determined by that statistic.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open EllipticTwist CAT Real DiskExit
open scoped Alphabet UpperHalfPlane

variable {X Y S L : Type}

def latticeCorrection (τ : ℍ) (x : X → ℂ) (α : ℂ) (i : Y → X) (q₀ : Y → ℂ)
    (n : X → IntRow) (y : Y) : ℂ :=
  q₀ y + α * (lat τ (n (i y)) - x (i y))

structure LatticeCode [Alphabet Y] (τ : ℍ) (x : X → ℂ) (α : ℂ) (i : Y → X)
    (read : (X → IntRow) → Y → S) (step : Y → L) (q₀ : Y → ℂ) (D : ℝ) : Prop where
  packed (n : X → IntRow) : FiberSeparated (read n) (latticeCorrection τ x α i q₀ n) (1/2)
  refines (n : X → IntRow) : Refines (fun y => (read n y, latticeCorrection τ x α i q₀ n y)) step
  entropy (n : X → IntRow) : shannon (read n) ≤ shannon step + D

variable {τ : ℍ} {x : X → ℂ} {r B ε : ℝ}

def readCenter (A : StateSpace) [Alphabet Y] (P : SimultaneousExit X τ r x B ε)
    (read : (X → IntRow) → Y → S) : A Y :=
  wCenter (P.loop (fun n => A.read (read n) 1) (A.read (read 0) 1))

theorem readCenter_mem [Alphabet Y] {A : StateSpace} (P : SimultaneousExit X τ r x B ε)
    (read : (X → IntRow) → Y → S) {c : Set (A Y)}
    (gc : Geoconvex c) (wc : WClosed c) (g : ∀ n, A.read (read n) 1 ∈ c) :
    readCenter A P read ∈ c :=
  wc _ (fun _ => P.loop_mem gc (fun _ => g _) (fun _ => g _))

theorem CircleIntegralBound.sqrt {f : Circle → ℝ} (h : CircleIntegralBound f B) (nn : ∀ z, 0 ≤ f z) :
    CircleIntegralBound (fun z => √(f z)) (√B) :=
  ⟨h.cont.sqrt, le_sqrt_of_sq_le (h.sq h.cont.sqrt (fun z => (sq_sqrt (nn z)).le)
    (MeasureTheory.integral_nonneg fun _ => sqrt_nonneg _) le_rfl)⟩

variable [Alphabet Y] {D : ℝ}

/-- Step distance estimate by a joint refinement. -/
theorem dist_joint (A : StateSpace) {u : ℝ} {T : Type} {t : Y → T} {s : Y → S} {l : Y → L}
    (hs : Refines t s) (hl : Refines t l)
    (he : shannon s ≤ shannon l + D) (hu : shannon t ≤ shannon s + u) :
    dist (A.read s 1) (A.read l 1) ≤ √D + 2 * √u := by
  rw [show √D + 2 * √u = √u + (√D + √u) by ring]
  refine (dist_triangle _ (A.read t 1) _).trans (add_le_add (le_sqrt_of_sq_le ?_)
    ((le_sqrt_of_sq_le (y := D+u) ?_).trans (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)))
  · rw [dist_comm, A.dist_read_of_refines hs zero_le_one]
    linarith
  · rw [A.dist_read_of_refines hl zero_le_one]
    linarith
  · have b (x : ℝ) : x ≤ √x ^ 2 := (sqrt_le_iff.mp le_rfl).2
    nlinarith [b D, b u, sqrt_nonneg D, sqrt_nonneg u]

variable {i : Y → X} {α : ℂ}

/-- Continuing queries along an exit. -/
def scaledPerturbation (P : SimultaneousExit X τ r x B ε) (α : ℂ) (i : Y → X) : DiskPerturbation Y (‖α‖^2 * B) :=
  let v : DiskPerturbation Y B :=
    ⟨fun z y => P.d z (i y) - x (i y), fun _ => (P.hol _).sub analyticOnNhd_const,
      fun _ => by rw [P.zero, sub_self],
      integral_meanSq_le _ (fun _ => (P.continuous_d _).sub continuous_const)
        (fun _ => P.moment _)⟩
  v.scale α

theorem scaledPerturbation_near (P : SimultaneousExit X τ r x B ε) (α : ℂ) (i : Y → X)
    (q₀ : Y → ℂ) {z : Circle} (hz : P.q z < 1) (y : Y) :
    ‖q₀ y + (scaledPerturbation P α i).d z y - latticeCorrection τ x α i q₀ (P.n z) y‖ ≤ ‖α‖ * 2 * r := by
  simp only [scaledPerturbation, DiskPerturbation.scale, latticeCorrection, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, norm_mul]
  rw [mul_assoc, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (P.near _ hz _).le (norm_nonneg _)

omit [Alphabet Y] in
theorem exit_error_nonneg (P : SimultaneousExit X τ r x B ε) : 0 ≤ ε :=
  (MeasureTheory.integral_nonneg P.nonneg).trans P.small

variable {q₀ : Y → ℂ} {read : (X → IntRow) → Y → S} {step : Y → L}

/-- Distance from the loop center to the comparison state at moment scale `M`. -/
theorem LatticeCode.step_bound (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε) {M : ℝ} (hM : 1 ≤ M)
    (hα : ‖α‖ * 2 * r ≤ M) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 2 * √(2 * log M + 8 + (32 / M^2) * (2 * (meanSq q₀ + ‖α‖^2 * B) + M^2) +
        4 * width Y * ε) := by
  let v := scaledPerturbation P α i
  let u := P.loop (fun n => A.read (read n) 1) (A.read (read 0) 1)
  have w := width_nonneg Y
  have q : CircleIntegralBound P.q ε := ⟨P.continuous_q, P.small⟩
  have b := ((CircleIntegralBound.const (2 * log M + 8)).add
    (((v.add_integral_bound q₀).add (.const (M^2))).mul (a := 32 / M^2) (by positivity))).add
      (q.mul (a := 4 * width Y) (by positivity))
  have ml := log_nonneg hM
  have c := (CircleIntegralBound.const (√D)).add ((b.sqrt (by
    intro z
    have := P.nonneg z
    have := meanSq_nonneg (fun y => q₀ y + v.d z y)
    positivity)).mul zero_le_two)
  refine (wCenter_dist_le u _).trans (c.smaller (by fun_prop) ?_).le
  intro z
  rw [← Metric.mem_closedBall]
  refine P.loop_mem (Geoconvex.closedBall _ _) ?_ ?_
  · intro hz
    let d := latticeCorrection τ x α i q₀ (P.n z)
    have m : meanSq d ≤ 2 * (meanSq (fun y => q₀ y + v.d z y) + M ^ 2) :=
      (meanSq_cmp _ _).trans (by
        gcongr
        exact meanSq_le fun y => (scaledPerturbation_near P α i q₀ hz y).trans hα)
    rw [Metric.mem_closedBall]
    refine dist_joint A .fst (h.refines _) (h.entropy _)
      (((h.packed _).shannon_le (by norm_num) hM).trans (add_le_add le_rfl ?_))
    have := P.nonneg z
    refine le_add_of_le_of_nonneg (add_le_add le_rfl ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq (by ring)
  · intro hz
    rw [Metric.mem_closedBall]
    refine dist_joint A .id .id (h.entropy 0) ?_
    rw [shannon_id]
    have := meanSq_nonneg (fun y => q₀ y + v.d z y)
    exact le_add_of_nonneg_of_le (shannon_nonneg _)
      (le_add_of_nonneg_of_le (by positivity) (by nlinarith only [w, hz]))

private theorem root_relax {a b t : ℝ} (ht : 0 ≤ t) (h : a ≤ (t/2)^2 * b) :
    2 * √a ≤ t * √b :=
  (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) zero_le_two).trans_eq (by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    ring)

theorem LatticeCode.rough (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε)
    {M : ℝ} (hM : 1 ≤ M) (hα : ‖α‖ * 2 * r ≤ M)
    (hq : ∀ y, ‖q₀ y‖ ≤ M) (hB : ‖α‖^2 * B ≤ M^2) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 32 * √(1 + log M + width Y * ε) := by
  refine (h.step_bound A P hM hα).trans (add_le_add le_rfl (root_relax (by norm_num) ?_))
  have : 32 / M ^ 2 * (2 * (meanSq q₀ + ‖α‖ ^ 2 * B) + M ^ 2) ≤ 160 := by
    field_simp
    linarith [meanSq_le hq]
  linarith [log_nonneg hM, mul_nonneg (width_nonneg Y) (exit_error_nonneg P)]

theorem LatticeCode.dist_le (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε)
    (hα : ‖α‖ * 2 * r ≤ 1) (hq : ∀ y, ‖q₀ y‖ ≤ 9) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 160 * √(1 + ‖α‖^2 * B + width Y * ε) := by
  refine (h.step_bound A P le_rfl hα).trans (add_le_add le_rfl (root_relax (by norm_num) ?_))
  rw [log_one]
  linarith [meanSq_le hq, (scaledPerturbation P α i).nonneg,
    mul_nonneg (width_nonneg Y) (exit_error_nonneg P)]

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
