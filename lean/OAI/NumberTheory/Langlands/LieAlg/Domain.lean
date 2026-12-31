module

public import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Exponential charts and their Jacobian
-/

open Filter Topology
open scoped ContDiff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Left-trivialized derivative of the exponential. -/
def dexp (x : LieAlg G) : LieAlg G →L[ℝ] LieAlg G :=
  fderiv ℝ (fun y ↦ log ((exp x)⁻¹ * exp y)) x

/-- Jacobian of the exponential (signed). -/
def expJac (x : LieAlg G) : ℝ := (dexp x).det

private lemma contDiff_det (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ContDiff ℝ ω (fun L : E →L[ℝ] E ↦ L.det) := by
  let b := Module.finBasis ℝ E
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply',
    LinearMap.toMatrix_apply]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_id.clm_apply contDiff_const)

/-- An open domain for the exponential chart, chosen small for convenience. -/
structure ExpDomain (U : Set (LieAlg G)) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  compact : IsCompact (closure U)
  left : Set.LeftInvOn log exp U
  lift : ∀ x ∈ U, ContDiffAt ℝ ω (fun z ↦ log (exp x * exp z)) 0
  smooth : ContDiffOn ℝ ω expJac U
  bounds : ∀ x ∈ U, expJac x ∈ Set.Icc (1 / 2) 2
  continuousAt : ∀ g ∈ exp '' U, ContinuousAt log g
  right : ∀ g ∈ exp '' U, ∀ᶠ h in 𝓝 g, exp (log h) = h

variable [IsMatrixLie G]

lemma hasFDerivAt_exp_left (x : LieAlg G) :
    HasFDerivAt (fun y ↦ log ((exp x)⁻¹ * exp y)) (dexp x) x :=
  ((contDiffAt_bch_left x).differentiableAt (by simp)).hasFDerivAt

lemma contDiffAt_dexp : ContDiffAt ℝ ω dexp (0 : LieAlg G) := by
  refine ContDiffAt.fderiv (f := fun x y ↦ log ((exp x)⁻¹ * exp y)) (n := ω)
    ?_ contDiffAt_id (by simp)
  have h : ContDiffAt ℝ ω (fun p : LieAlg G × LieAlg G ↦ log (exp p.1 * exp p.2)) (-0, 0) := by
    simpa using! contDiffAt_bch (G := G)
  simpa [Function.comp_def] using! h.comp
    (0, 0) (contDiffAt_fst.neg.prodMk contDiffAt_snd)

lemma contDiffAt_expJac : ContDiffAt ℝ ω expJac (0 : LieAlg G) :=
  ((contDiff_det _).contDiffAt).comp _ contDiffAt_dexp

lemma dexp_zero : dexp (0 : LieAlg G) = 1 := by
  apply (hasFDerivAt_exp_left _).unique
  simp only [exp_zero, inv_one, one_mul]
  exact (hasFDerivAt_id _).congr_of_eventuallyEq eventually_log_exp

lemma expJac_zero : expJac (0 : LieAlg G) = 1 := by
  simp [expJac, dexp_zero, ContinuousLinearMap.det]

variable (G) in
lemma exists_expDomain : ∃ U : Set (LieAlg G), ExpDomain U := by
  have h₁ : ∀ᶠ x : LieAlg G in 𝓝 0, ContDiffAt ℝ ω (fun z ↦ log (exp x * exp z)) 0 := by
    have ht : Tendsto (fun x : LieAlg G ↦ (x, (0 : LieAlg G))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (contDiffAt_bch.eventually (by simp))] with x hx
    exact hx.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ : ∀ᶠ x : LieAlg G in 𝓝 0, expJac x ∈ Set.Icc (1 / 2) 2 :=
    contDiffAt_expJac.continuousAt.eventually (by
      rw [expJac_zero]
      exact Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_log_exp.and (h₁.and ((contDiffAt_expJac.eventually (by simp)).and
      (h₂.and (tendsto_exp_zero.eventually (eventually_continuousAt_log.and
        eventually_exp_log.eventually_nhds))))))
  refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    (isCompact_closedBall ..).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,
    fun _ hx ↦ (h hx).1, fun _ hx ↦ (h hx).2.1, fun _ hx ↦ (h hx).2.2.1.contDiffWithinAt,
    fun _ hx ↦ (h hx).2.2.2.1, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (h hx).2.2.2.2.1
  · rintro _ ⟨x, hx, rfl⟩; exact (h hx).2.2.2.2.2

namespace ExpDomain

variable {U : Set (LieAlg G)}

omit [IsMatrixLie G] in
lemma pos (h : ExpDomain U) {x} (hx : x ∈ U) : 0 < expJac x :=
  lt_of_lt_of_le (by norm_num) (h.bounds _ hx).1

omit [IsMatrixLie G] in
lemma isOpen_image (h : ExpDomain U) : IsOpen (exp '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have he : exp x ∈ exp '' U := Set.mem_image_of_mem _ hx
  filter_upwards [h.right _ he, (h.continuousAt _ he).preimage_mem_nhds
    (h.isOpen.mem_nhds (by rwa [h.left hx]))] with g hg hu
  exact ⟨_, hu, hg⟩

/-- Transition by left multiplication: `r z = log (g * exp z)`. -/
lemma transition (h : ExpDomain U) {g : G} {x : LieAlg G}
    (hy : g * exp x ∈ exp '' U) :
    let r (z) := log (g * exp z)
    DifferentiableAt ℝ r x ∧ dexp x = (dexp (r x)).comp (fderiv ℝ r x) := by
  intro r
  obtain ⟨y, hyU, ey⟩ := hy
  have er : r x = y := by unfold r; rw [← ey, h.left hyU]
  have ht (a : G) : Tendsto (fun z ↦ a * exp z) (𝓝 x) (𝓝 (a * exp x)) :=
    (continuous_const.mul continuous_exp).tendsto _
  have hd : DifferentiableAt ℝ r x := by
    have hk : DifferentiableAt ℝ (fun z ↦ log (exp y * exp z))
        (log ((exp x)⁻¹ * exp x)) := by
      rw [inv_mul_cancel, log_one]
      exact (h.lift _ hyU).differentiableAt (by simp)
    apply (hk.comp x (hasFDerivAt_exp_left x).differentiableAt).congr_of_eventuallyEq
    have ht₀ := ht (exp x)⁻¹
    rw [inv_mul_cancel] at ht₀
    filter_upwards [ht₀.eventually eventually_exp_log] with z hz
    rw [Function.comp_apply, hz, ey, mul_assoc, mul_inv_cancel_left]
  refine ⟨hd, (hasFDerivAt_exp_left _).unique ?_⟩
  apply ((hasFDerivAt_exp_left _).comp x hd.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [(ht g).eventually (h.right _ ⟨_, hyU, ey⟩)] with z hz
  simp [er, ey, show exp (r z) = _ from hz, mul_assoc]

end ExpDomain

end OAI.NumberTheory.Langlands.LieAlg
