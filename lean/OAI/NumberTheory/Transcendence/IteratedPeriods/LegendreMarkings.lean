module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreCharts
import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Fields.Core
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import Mathlib.Topology.Separation.Lemmas

/-! # IsComparisonMatrix, continuity, and markings -/

noncomputable section

public section
/-! ## Algebraic facts on the parameter line -/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

variable {K L : Type} [Field K] [Field L]
variable (σ : K →+* L) {z : K}

lemma IsSmoothParameter.ne (hz : IsSmoothParameter z) : z*(z-1) ≠ 0 :=
  mul_ne_zero hz.1 (sub_ne_zero.mpr hz.2)

lemma isSmoothParameter_map : IsSmoothParameter (σ z) ↔ IsSmoothParameter z := by
  simp [IsSmoothParameter, map_eq_zero, map_eq_one_iff _ σ.injective]

lemma map_jInvariant : σ (jInvariant z) = jInvariant (σ z) := by
  simp [jInvariant, map_ofNat]

lemma map_a : σ (a z) = a (σ z) := by simp [a, map_ofNat]
lemma map_b : σ (b z) = b (σ z) := by simp [b, map_ofNat]

open WeierstrassCurve

lemma j_eq [CharZero K] (hz : IsSmoothParameter z) :
    let W := (short z hz).ellipticCurve
    W.j = jInvariant z := by
  dsimp only
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', mul_comm]
  change (curve z).c₄ ^ 3 * (curve z).Δ⁻¹ = jInvariant z
  rw [curve_discriminant]
  simp only [c₄, curve, b₂, b₄, a, jInvariant]
  have := hz.ne
  field_simp
  ring

section
open Polynomial

private def pol (u : K) : Polynomial K :=
  256 * (X^2-X+1)^3 - C u * (X*(X-1))^2

private lemma degree_pol [CharZero K] (u : K) : (pol u).natDegree = 6 := by
  unfold pol
  compute_degree!

lemma exists_jInvariant_eq (u : ℂ) : ∃ z, IsSmoothParameter z ∧ jInvariant z = u := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (pol u)
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [degree_pol]; decide)))
  simp only [pol, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat,
    aeval_X, aeval_C, Algebra.algebraMap_self_apply] at hz
  have h : IsSmoothParameter z := by
    constructor
    · rintro rfl; norm_num at hz
    · rintro rfl; norm_num at hz
  exact ⟨z, h, (div_eq_iff (pow_ne_zero _ h.ne)).mpr (sub_eq_zero.mp hz)⟩

variable {z : ℂ}

lemma jInvariant_mem (F : CF) (hz : z ∈ F) : jInvariant z ∈ F :=
  (map_jInvariant F.val.toRingHom (z := (⟨z,hz⟩ : F))) ▸
    (jInvariant (⟨z,hz⟩ : F)).prop

lemma jInvariant_mem_iff (F : CF) [IsAlgClosed F] (hz : IsSmoothParameter z) :
    jInvariant z ∈ F ↔ z ∈ F := by
  refine ⟨fun h => ?_, jInvariant_mem F⟩
  let u : F := ⟨_, h⟩
  rw [← IntermediateField.isAlgebraic_iff_mem]
  refine ⟨pol u, ?_, ?_⟩
  · apply ne_zero_of_natDegree_gt (n := 0)
    rw [degree_pol]
    decide
  simp only [pol, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat,
    aeval_X, aeval_C]
  change _ - jInvariant z * _ = 0
  rw [jInvariant, div_mul_cancel₀ _ (pow_ne_zero _ hz.ne), sub_self]

end
variable {z : ℂ}
@[simp] lemma parameterCoordinates_zero : parameterCoordinates z 0 = z := rfl
@[simp] lemma chart_comparisonMatrix (B : ComparisonBranch) : B.chart.comparison (parameterCoordinates z) = B.comparisonMatrix z := rfl

lemma map_parameterCoordinates (σ : ℂ →+* ℂ) : σ ∘ parameterCoordinates z = parameterCoordinates (σ z) := by
  funext i
  fin_cases i <;> simp [parameterCoordinates]

lemma parameterCoordinates_mem_iff (F : CF) : (∀ i, parameterCoordinates z i ∈ F) ↔ z ∈ F := by
  refine ⟨fun h => h 0, fun h i => ?_⟩
  fin_cases i
  · exact h
  · exact F.inv_mem (F.mul_mem h (F.sub_mem h F.one_mem))

@[simp] lemma ComparisonBranch.coordinates_mem_iff (B : ComparisonBranch) : parameterCoordinates z ∈ B.chart.dom ↔ z ∈ B.dom := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨w, hw, e⟩
  rw [← parameterCoordinates_zero (z := z), ← e]
  exact hw

lemma isOpen_smoothParameters : IsOpen {z : ℂ | IsSmoothParameter z} :=
  (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun continuous_id continuous_const)

open MvPolynomial in
lemma parameterCoordinates_eq_of_mem_algLocus (hz : IsSmoothParameter z) {x : Fin 2 → ℂ}
    (hx : x ∈ algLocus qbar (parameterCoordinates z)) :
    parameterCoordinates (x 0) = x := by
  let p : MvPolynomial (Fin 2) qbar := X 0 * (X 0 - 1) * X 1 - 1
  have e := hx p (by
    simp [p, parameterCoordinates, -mul_inv_rev, hz.ne])
  simp [p, sub_eq_zero] at e
  ext i
  fin_cases i
  · rfl
  · exact inv_eq_of_mul_eq_one_right e

open Topology in
lemma ComparisonBranch.local_dom (B : ComparisonBranch) (x : Fin 2 → ℂ) (hx : x ∈ B.chart.dom) :
    B.chart.dom ∈ 𝓝[algLocus qbar x] x := by
  obtain ⟨z,hz,rfl⟩ := hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((continuous_apply (0 : Fin 2)).continuousAt.preimage_mem_nhds (B.isOpen.mem_nhds hz))]
    with y hy h0
  exact ⟨y 0, h0, parameterCoordinates_eq_of_mem_algLocus (B.good hz) hy⟩

lemma IsComparisonMatrix.det {M : Mat} (h : IsComparisonMatrix z M) : M.det ≠ 0 := by
  obtain ⟨-,r,-,rfl⟩ := h
  exact r.period.det_ne_zero

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

end

/-! ## Descent of period matrices via the lattice table -/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

open EllipticCohomologyFrame Matrix Module Cell Filter

lemma exists_basis_toMatrix_eq {n V : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℚ V] (b : Basis n ℚ V) (m : GL n ℚ) :
    ∃ b' : Basis n ℚ V, b.toMatrix b' = m.val := by
  have h := m.isUnit.map (toLinAlgEquiv b)
  let f := LinearMap.GeneralLinearGroup.toLinearEquiv h.unit
  refine ⟨b.map f, ?_⟩
  calc
    _ = LinearMap.toMatrix b b (toLin b b m.val) := by
      ext i j
      rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]; rfl
    _ = _ := LinearMap.toMatrix_toLin ..

variable [Geo.Comparison] {K : Type} [Field K]

lemma exists_period_change {S : ShortWeierstrassModel K} {σ : K →+* ℂ}
    (r : S.cell.Frames σ 1 (Fin 2)) (m : RationalMarkingChange) :
    ∃ r' : S.cell.Frames σ 1 (Fin 2), r'.d = r.d ∧ r'.period.val = r.period.val * markingChangeMatrix m := by
  obtain ⟨b, hb⟩ := exists_basis_toMatrix_eq r.b m
  refine ⟨⟨b, r.d⟩, rfl, ?_⟩
  simpa [hb] using (Frames.period_change ⟨b, r.d⟩ r)

lemma exists_marking_change {S : ShortWeierstrassModel K} {σ : K →+* ℂ}
    (r r' : S.cell.Frames σ 1 (Fin 2)) (hd : r'.d = r.d) :
    ∃ m, r'.period.val = r.period.val * markingChangeMatrix m := by
  let m : RationalMarkingChange := {
    val := r.b.toMatrix r'.b
    inv := r'.b.toMatrix r.b
    val_inv := by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]
    inv_val := by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self] }
  exact ⟨m, by simpa [hd] using! r'.period_change r⟩

omit [Geo.Comparison] in
lemma calibrate [CharZero K] (cal : EllipticCohomologyCalibration) (σ : K →+* ℂ)
    {z : K} (hz : IsSmoothParameter z) {T} (ht : IsPeriodTable (σ z) T) :
    let S := short z hz
    ∃ r : S.cell.Frames σ 1 (Fin 2), (∀ d, IsNormalizedBasis S d ↔ d = r.d) ∧
      S.cell.FD 1 1 = K ∙ r.d 0 ∧ T⁻¹ᵀ = r.period.val := by
  obtain ⟨L, q, ha, hb, hq, ht⟩ := ht
  have hm : MatchesLattice (short z hz) σ L :=
    ⟨by rw [ha, g₂, ← map_a]; rfl, by rw [hb, g₃, ← map_b]; rfl⟩
  obtain ⟨r, hd, hu, hF, hp⟩ := cal _ σ L hm q hq
  refine ⟨r, fun d => ⟨hu d, fun h => h.symm ▸ hd⟩, hF, ?_⟩
  rw [ht, transpose_nonsing_inv, ← hp]
  simp

public theorem comparisonMatrices_of_period_tables (cal : EllipticCohomologyCalibration) (sol : LocalSolutions) : ComparisonMatrices := by
  have table {z} (hz : IsSmoothParameter z) : ∃ T, IsPeriodTable z T :=
    let ⟨T, h⟩ := sol z hz
    ⟨T z, h.self_of_nhds.1⟩
  have realize {z} (hz : IsSmoothParameter z) {T} (ht : IsPeriodTable z T) : IsComparisonMatrix z T⁻¹ᵀ :=
    let ⟨r, hu, _, hp⟩ := calibrate cal (RingHom.id ℂ) hz ht
    ⟨hz, r, (hu _).mpr rfl, hp⟩

  have rotate {z} {M} (h : IsComparisonMatrix z M) (m) : IsComparisonMatrix z (M * Legendre.markingChangeMatrix m) := by
    obtain ⟨hz, r, hd, rfl⟩ := h
    obtain ⟨r', he, hp⟩ := exists_period_change r m
    exact ⟨hz, r', he.symm ▸ hd, hp.symm⟩
  have orbit {z} {M M'} (h : IsComparisonMatrix z M) (h' : IsComparisonMatrix z M') :
      ∃ m, M' = M * Legendre.markingChangeMatrix m := by
    obtain ⟨hz, r, hd, rfl⟩ := h
    obtain ⟨_, r', hd', rfl⟩ := h'
    obtain ⟨T, ht⟩ := table hz
    obtain ⟨_, hu, -⟩ := calibrate cal (RingHom.id ℂ) hz ht
    exact exists_marking_change r r' (((hu _).mp hd').trans ((hu _).mp hd).symm)
  refine ⟨?_, realize, rotate, orbit, ?_⟩
  · intro z hz
    obtain ⟨_, ht⟩ := table hz
    exact ⟨_, realize hz ht⟩
  intro K _ _ σ z hz
  have hz' := (isSmoothParameter_map σ).mpr hz
  obtain ⟨T, ht⟩ := table hz'
  obtain ⟨r, hu, hF, hp⟩ := calibrate cal σ hz ht
  have hr := hp ▸ realize hz' ht
  refine ⟨_, hu, hF, fun M => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨m, rfl⟩ := orbit hr h
    obtain ⟨r', he, hp'⟩ := exists_period_change r m
    exact ⟨r', he, hp'.symm⟩
  · rintro ⟨r', he, rfl⟩
    obtain ⟨m, hm⟩ := exists_marking_change r r' he
    rw [hm]
    exact rotate hr m

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

/-! ## Comparing markings -/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre

open Matrix Topology Filter Set

private lemma unit (B : ComparisonBranch) {z} (hz : z ∈ B.dom) : IsUnit (B.comparisonMatrix z).det :=
  isUnit_iff_ne_zero.mpr (B.comparison z hz).det

private lemma inv_cont (B : ComparisonBranch) :
    ContinuousOn (fun z => (B.comparisonMatrix z)⁻¹) B.dom := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.comp (continuousAt_matrix_inv (B.comparisonMatrix z) ?_)
    (B.continuous.continuousAt (B.isOpen.mem_nhds hz))
  simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (unit B hz).ne_zero

/-- Transition matrices are locally eventually_comparison_eq_mul. -/
lemma eventually_comparison_eq_mul (p : ComparisonMatrices) (B B' : ComparisonBranch) {z}
    (hz : z ∈ B.dom) (hz' : z ∈ B'.dom) :
    ∃ m, ∀ᶠ y in 𝓝 z, B'.comparisonMatrix y = B.comparisonMatrix y * markingChangeMatrix m := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℚ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℚ))
  have : Countable RationalMarkingChange := Units.val_injective.countable
  let : MetricSpace Mat := inferInstanceAs (MetricSpace (Fin 2 → Fin 2 → ℂ))
  let S := B.dom ∩ B'.dom
  let f := fun y => (B.comparisonMatrix y)⁻¹ * B'.comparisonMatrix y
  have hf : ContinuousOn f S :=
    ((inv_cont B).mono inter_subset_left).mul
      (B'.continuous.mono inter_subset_right)
  have rat y (hy : y ∈ S) : f y ∈ range markingChangeMatrix := by
    obtain ⟨m, hm⟩ := p.transitive (B.comparison y hy.1) (B'.comparison y hy.2)
    exact ⟨m, by unfold f; rw [hm, ← mul_assoc,
      nonsing_inv_mul _ (unit B hy.1), one_mul]⟩

  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (show S ∈ 𝓝 z from
    (B.isOpen.inter B'.isOpen).mem_nhds ⟨hz, hz'⟩)
  have sub : (f '' Metric.ball z r).Subsingleton :=
    (countable_range markingChangeMatrix).isTotallyDisconnected _
      (image_subset_iff.mpr fun y hy => rat y (h hy))
      ((convex_ball z r).isPreconnected.image f (hf.mono h))
  obtain ⟨m, hm⟩ := rat z ⟨hz,hz'⟩
  refine ⟨m, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with y hy
  rw [hm, show f z = f y from sub ⟨_, Metric.mem_ball_self hr, rfl⟩ ⟨_, hy, rfl⟩,
    show f y = (B.comparisonMatrix y)⁻¹ * B'.comparisonMatrix y from rfl,
    ← mul_assoc, mul_nonsing_inv _ (unit B (h hy).1), one_mul]

lemma horizontalAt_of_eventually_eq_mul {c c' : ℂ → Mat} {A : Mat} {z}
    (h : HorizontalAt c z) (e : ∀ᶠ y in 𝓝 z, c' y = c y * A) :
    HorizontalAt c' z := by
  intro i k
  rw [e.self_of_nhds, ← mul_assoc]
  suffices HasDerivAt (fun y => (c y * A) i k) (-((connectionAt z * c z) * A) i k) z from
    this.congr_of_eventuallyEq (e.mono fun y hy => congrArg (fun M : Mat => M i k) hy)
  simpa only [mul_apply, neg_mul, Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h i j).mul_const (A j k))

lemma exists_horizontalBranch (sol : LocalSolutions) (p : ComparisonMatrices)
    {z} (hz : IsSmoothParameter z) :
    ∃ B : ComparisonBranch, z ∈ B.dom ∧ HorizontalAt B.comparisonMatrix z := by
  obtain ⟨T, hT⟩ := sol z hz
  obtain ⟨S, h, hopen, h0⟩ := mem_nhds_iff.mp
    (inter_mem (isOpen_smoothParameters.mem_nhds hz) hT)
  refine ⟨{ dom := S, comparisonMatrix := fun t => (T t)⁻¹ᵀ, isOpen := hopen,
            continuous := ?_,
            comparison := fun _ ht => p.table (h ht).1 (h ht).2.1 },
    h0, (h h0).2.2⟩
  intro y hy
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun t i k => ((T t)⁻¹ᵀ) i k) y
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
    ((h hy).2.2 i k).continuousAt

lemma horizontal_of_hasDerivAt (B : ComparisonBranch) (h : ∀ z ∈ B.dom, HorizontalAt B.comparisonMatrix z) :
    B.chart.Horizontal where
  det := by
    rintro _ ⟨z,hz,rfl⟩
    rw [Subsingleton.elim (α := DecidableEq (Fin 2))
      (fun a b => Classical.propDecidable (a = b)) inferInstance]
    exact (B.comparison z hz).det
  deriv := by
    rintro _ ⟨z,hz,rfl⟩ i k
    let pr : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    have h0 := (h z hz i k).hasFDerivAt
    rw [show z = pr (parameterCoordinates z) from rfl] at h0
    have h1 := h0.comp (parameterCoordinates z) pr.hasFDerivAt
    refine ⟨_, h1.hasFDerivWithinAt, fun v => ?_⟩
    have A0 : B.chart.connectionMatrix (parameterCoordinates z) (0 : Fin 2) = connectionAt z := rfl
    have A1 : B.chart.connectionMatrix (parameterCoordinates z) (1 : Fin 2) = 0 := by
      change (0 : Matrix (Fin 2) (Fin 2) _).map _ = _
      ext; simp
    rw [Fin.sum_univ_two, A0, A1, zero_mul, Matrix.zero_apply, zero_mul, add_zero]
    change v (0 : Fin 2) * (-(connectionAt z * B.chart.comparison (parameterCoordinates z)) i k) = _
    rw [mul_comm, neg_mul]
  local_dom := B.local_dom

public theorem comparisonCharts_of_period_tables (sol : LocalSolutions) (p : ComparisonMatrices) :
    ComparisonCharts := by
  have hor (B : ComparisonBranch) (z) (hz : z ∈ B.dom) : HorizontalAt B.comparisonMatrix z := by
    obtain ⟨B', hz', h⟩ := exists_horizontalBranch sol p (B.good hz)
    obtain ⟨_, e⟩ := Legendre.eventually_comparison_eq_mul p B' B hz' hz
    exact horizontalAt_of_eventually_eq_mul h e
  refine ⟨p, ?_, fun B B' => Legendre.eventually_comparison_eq_mul p B B', ?_,
    fun B => horizontal_of_hasDerivAt B (hor B)⟩
  · intro z M h
    obtain ⟨B,hz,_⟩ := exists_horizontalBranch sol p h.choose
    obtain ⟨m, rfl⟩ := p.transitive (B.comparison z hz) h
    exact ⟨{ dom := B.dom, comparisonMatrix := fun t => B.comparisonMatrix t * markingChangeMatrix m, isOpen := B.isOpen,
             continuous := B.continuous.mul continuousOn_const,
             comparison := fun t ht => p.mul_marking (B.comparison t ht) m },
      hz, rfl⟩
  · intro B i k
    exact DifferentiableOn.analyticOnNhd
      (fun z hz => (hor B z hz i k).differentiableAt.differentiableWithinAt) B.isOpen

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre
