module

public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.CompactUnitary
public import Mathlib.Topology.ContinuousMap.Compact
import OAI.NumberTheory.Langlands.URep.UnitBasis
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Peter–Weyl (density)

Averaging rank-one operators along a compact orbit gives a compact operator
commuting with the action. By the compact self-adjoint spectral theorem this implies
`dense_finite_orbit`: a strongly continuous unitary representation has a dense
subspace of vectors with finite dimensional orbit span.

On the right regular representation this gives `approx_urep`: uniform approximation
of every continuous function by a matrix coefficient. Deduce separation of points
and `exists_urep_injective` for groups with no small subgroups.
-/

open scoped InnerProductSpace

noncomputable section
open Filter MeasureTheory

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

namespace PeterWeyl

open InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : G →* (E ≃ₗᵢ[ℂ] E))

private abbrev cyclic (v : E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (fun g ↦ ρ g v))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TopologicalSpace G] in
private lemma mem_cyclic (v : E) (g : G) : ρ g v ∈ cyclic ρ v :=
  Submodule.subset_span ⟨_, rfl⟩

private def finiteVectors : Submodule ℂ E where
  carrier := {v | FiniteDimensional ℂ (cyclic ρ v)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    have h : cyclic ρ 0 = ⊥ := by simp [cyclic]
    rw [h]
    infer_instance
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    apply Submodule.finiteDimensional_of_le (S₂ := cyclic ρ x ⊔ cyclic ρ y)
    rw [cyclic, Submodule.span_le]
    rintro _ ⟨g, rfl⟩; dsimp only
    rw [map_add]
    exact Submodule.add_mem_sup (mem_cyclic ρ x g) (mem_cyclic ρ y g)
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    apply Submodule.finiteDimensional_of_le (S₂ := cyclic ρ x)
    rw [cyclic, Submodule.span_le]
    rintro _ ⟨g, rfl⟩; dsimp only
    rw [map_smul]
    exact (cyclic ρ x).smul_mem _ (mem_cyclic ρ x g)

variable [CompleteSpace E]

open Module.End ContinuousLinearMap

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
private lemma vanishes_orthogonal {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) (hS : T.IsSymmetric)
    (h : ∀ g x, T (ρ g x) = ρ g (T x))
    {v : E} (hv : v ∈ (finiteVectors ρ)ᗮ) : T v = 0 := by
  rw [← Submodule.mem_bot ℂ,
    ← orthogonalComplement_iSup_eigenspaces_eq_bot hT hS,
    ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  intro c u hu
  rw [mem_eigenspace_iff] at hu
  change T u = _ at hu
  rw [show ⟪u, T v⟫_ℂ = ⟪T u, v⟫_ℂ from (hS u v).symm, hu, inner_smul_left]
  by_cases hc : c = 0
  · simp [hc]
  suffices u ∈ finiteVectors ρ by rw [hv _ this, mul_zero]
  have := finite_dimensional_eigenspace hT c hc
  apply Submodule.finiteDimensional_of_le (S₂ := eigenspace T.toLinearMap c)
  rw [cyclic, Submodule.span_le]
  rintro _ ⟨g, rfl⟩; dsimp only
  exact mem_eigenspace_iff.mpr (by change T _ = _; rw [h, hu, map_smul])

variable [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private lemma compact_form (h : ∀ v, Continuous (fun g ↦ ρ g v)) (v : E) :
    ∃ T : E →L[ℂ] E, IsCompactOperator T ∧ ∀ x y,
      ⟪x, T y⟫_ℂ = ∫ g, ⟪ρ g v, y⟫_ℂ * ⟪x, ρ g v⟫_ℂ ∂haarProb G := by
  let F (g : G) := rankOne ℂ (ρ g v) (ρ g v)
  have hc : Continuous F := by
    have h' := (rankOne ℂ (E := E) (F := E)).flip.continuous.comp (h v)
    simpa [Function.comp_def, F] using h'.clm_apply (h v)
  have hi : Integrable F (haarProb G) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, F g ∂haarProb G, ?_, fun x y ↦ ?_⟩
  · have hv : Convex ℝ {T : E →L[ℂ] E | IsCompactOperator T} := by
      intro X hX Y hY a b _ _ _
      exact (IsCompactOperator.smul hX a).add (IsCompactOperator.smul hY b)
    apply hv.integral_mem isClosed_setOfPred_isCompactOperator _ hi
    refine Eventually.of_forall fun g ↦ ?_
    simp only [F, rankOne_def', Set.mem_ofPred_eq]
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (toSpanSingleton ℂ (ρ g v))).comp_clm (innerSL ℂ (ρ g v))
  · rw [integral_apply hi, ← integral_inner]
    · simp [F, inner_smul_right]
    · exact (hc.clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

omit [T2Space G] in
private lemma orthogonal_finiteVectors (h : ∀ v, Continuous (fun g ↦ ρ g v)) :
    (finiteVectors ρ)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨T, hT, e⟩ := compact_form ρ h v
  have hS : T.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    rw [← inner_conj_symm, e, e, ← integral_conj]
    simp_rw [map_mul, inner_conj_symm]
    simp_rw [mul_comm]
  have he (g : G) (y : E) : T (ρ g y) = ρ g (T y) := by
    apply ext_inner_left ℂ
    intro x
    obtain ⟨x, rfl⟩ := (ρ g).surjective x
    rw [(ρ g).inner_map_map, e, e, ← integral_mul_left_eq_self _ g]
    have e' (k : G) : ρ (g * k) v = ρ g (ρ k v) := by rw [map_mul]; rfl
    simp_rw [e', (ρ g).inner_map_map]
  rw [Submodule.mem_bot]
  by_contra hne
  have hc : Continuous (fun g ↦ ‖⟪ρ g v, v⟫_ℂ‖ ^ 2) :=
    ((h v).inner continuous_const).norm.pow 2
  have hp : 0 < ∫ g, ‖⟪ρ g v, v⟫_ℂ‖ ^ 2 ∂haarProb G :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1) hc
      (hc.integrable_of_hasCompactSupport <| HasCompactSupport.of_compactSpace _)
      (fun _ ↦ sq_nonneg _) (by simpa using hne)
  specialize e v v
  have e' (u : E) : ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ = ↑(‖⟪u, v⟫_ℂ‖ ^ 2) := by
    rw [← inner_conj_symm v, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [vanishes_orthogonal ρ hT hS he hv, inner_zero_right] at e
  simp_rw [e', integral_complex_ofReal] at e
  exact hp.ne (by exact_mod_cast e)

end
end PeterWeyl
open PeterWeyl

set_option linter.unusedSectionVars false in -- T2 not needed
public lemma dense_finite_orbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (h : ∀ v, Continuous (fun g ↦ ρ g v)) :
    Dense {v : E | FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun g ↦ ρ g v)))} := by
  borelize G
  change Dense (finiteVectors ρ : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff, ← orthogonal_finiteVectors ρ h]
  exact fun _ hv _ hx ↦ hv _ ((finiteVectors ρ).le_topologicalClosure hx)

namespace PeterWeyl
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : G →* (E ≃ₗᵢ[ℂ] E))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
private lemma coeff_cyclic (h : ∀ v, Continuous (fun g ↦ ρ g v))
    (u v : E) (hv : FiniteDimensional ℂ (cyclic ρ v)) :
    ∃ (X : URep G) (x y : X.Space), ∀ g, ⟪u, ρ g v⟫_ℂ = ⟪x, X.act g y⟫_ℂ := by
  let p := cyclic ρ v
  let r (g : G) : Module.End ℂ p := (ρ g).toLinearEquiv.toLinearMap.restrict <| by
    change p ≤ p.comap _
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change (ρ g * ρ k) v ∈ p
    rw [← map_mul]
    exact mem_cyclic ρ v _
  let s : G →* Module.End ℂ p :=
    { toFun := r
      map_one' := LinearMap.ext fun x ↦ Subtype.ext (by change ρ 1 x = _; rw [map_one]; rfl)
      map_mul' g k := LinearMap.ext fun x ↦ Subtype.ext
        (by change ρ (g * k) x = _; rw [map_mul]; rfl) }
  obtain ⟨X, e, he⟩ := URep.exists_isometry s
    (fun x ↦ continuous_induced_rng.mpr (h x))
    (fun g x ↦ (ρ g).norm_map _)
  let v' : p := ⟨v, by simpa using mem_cyclic ρ v 1⟩
  refine ⟨X, e (p.orthogonalProjectionOnto u), e v', fun g ↦ ?_⟩
  rw [← he, e.inner_map_map, p.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rfl

private lemma approx_coeff [CompleteSpace E]
    (h : ∀ v, Continuous (fun g ↦ ρ g v)) (u v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : URep G) (x y : X.Space), ∀ g,
      ‖⟪u, ρ g v⟫_ℂ - ⟪x, X.act g y⟫_ℂ‖ < ε := by
  have hc : Continuous (fun w ↦ ‖u‖ * ‖v - w‖) := by fun_prop
  obtain ⟨w, hw, hw'⟩ := (dense_finite_orbit ρ h).exists_mem_open
    (isOpen_lt hc (continuous_const (y := ε))) ⟨v, by simpa using hε⟩
  obtain ⟨X, x, y, he⟩ := coeff_cyclic ρ h u w hw
  refine ⟨X, x, y, fun g ↦ ?_⟩
  rw [← he, ← inner_sub_right, ← map_sub]
  apply (norm_inner_le_norm ..).trans_lt
  rwa [(ρ g).norm_map]

end

section
omit [T2Space G]
variable [MeasurableSpace G] [BorelSpace G]
local notation "μ" => haarProb G
local notation "H" => (Lp ℂ 2 μ)

private lemma regular : ∃ r : G →* (H ≃ₗᵢ[ℂ] H),
    (∀ v, Continuous (fun g ↦ r g v)) ∧
      ∀ g v, r g v = Lp.compMeasurePreserving _ (measurePreserving_mul_right μ g) v := by
  let q (g : G) : H →ₗᵢ[ℂ] H :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_right μ g)
  have q_one (v : H) : q 1 v = v := by
    simp [q, Lp.compMeasurePreservingₗᵢ, Lp.compMeasurePreservingₗ]
    exact Lp.compMeasurePreserving_id_apply v
  have q_mul (g k : G) (v : H) : q (g * k) v = q g (q k v) := by
    have h := Lp.compMeasurePreserving_comp_apply v
      (measurePreserving_mul_right μ k) (measurePreserving_mul_right μ g)
    simp only [Function.comp_def, mul_assoc] at h
    exact h
  let r : G →* (H ≃ₗᵢ[ℂ] H) :=
    { toFun g :=
        { q g with
          invFun := q g⁻¹
          left_inv v := by change q g⁻¹ (q g v) = _; rw [← q_mul, inv_mul_cancel, q_one]
          right_inv v := by change q g (q g⁻¹ v) = _; rw [← q_mul, mul_inv_cancel, q_one] }
      map_one' := LinearIsometryEquiv.ext q_one
      map_mul' g k := LinearIsometryEquiv.ext (q_mul g k) }
  refine ⟨r, fun v ↦ ?_, fun _ _ ↦ rfl⟩
  let R : C(G, C(G, G)) := ContinuousMap.curry ⟨_, continuous_snd.mul continuous_fst⟩
  exact (continuous_const (y := v)).compMeasurePreservingLp R.continuous
    (measurePreserving_mul_right μ) (by norm_num)

private lemma approx_regular (f : C(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : H, ∀ g,
      ‖f g - ⟪u, Lp.compMeasurePreserving _ (measurePreserving_mul_right μ g) v⟫_ℂ‖ ≤ ε := by
  let F : C(G, C(G, ℂ)) :=
    ContinuousMap.curry ⟨_, f.continuous.comp (continuous_fst.mul continuous_snd)⟩
  let s := {x | ‖f - F x‖ < ε}
  have he : F 1 = f := ContinuousMap.ext fun g ↦ show f (1 * g) = f g by rw [one_mul]
  have hs : IsOpen s :=
    isOpen_lt (continuous_const.sub F.continuous).norm continuous_const
  have hp : 0 < (μ).real s := ENNReal.toReal_pos
    (hs.measure_pos μ ⟨1, by simpa [s, he] using hε⟩).ne' (measure_ne_top _ _)
  have hf : MemLp f 2 μ := f.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨((μ).real s)⁻¹ • indicatorConstLp 2 hs.measurableSet (measure_ne_top μ s) (1 : ℂ),
    hf.toLp _, fun g ↦ ?_⟩
  have hi : Integrable (fun x ↦ f (x * g)) ((μ).restrict s) :=
    (f.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [inner_smul_left_eq_smul, L2.inner_indicatorConstLp_one, Lp.toLp_compMeasurePreserving,
    integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp _))]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← Real.norm_of_nonneg hp.le, ← norm_smul, smul_sub]
  simp only [Function.comp_apply, Real.norm_of_nonneg hp.le]
  rw [smul_inv_smul₀ hp.ne', ← setIntegral_const, ← integral_sub (integrable_const _) hi,
    mul_comm _ ε]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro x hx
  exact ((f - F x).norm_coe_le_norm g).trans (le_of_lt hx)

end
end PeterWeyl

/-- Approximation by a single matrix coefficient. -/
public lemma approx_urep (f : C(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : URep G) (u v : X.Space), ∀ g, ‖f g - ⟪u, X.act g v⟫_ℂ‖ < ε := by
  borelize G
  obtain ⟨r, hr, er⟩ := regular (G := G)
  obtain ⟨u, v, h⟩ := approx_regular f (half_pos hε)
  obtain ⟨X, x, y, h'⟩ := approx_coeff r hr u v (half_pos hε)
  refine ⟨X, x, y, fun g ↦ ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪u, r g v⟫_ℂ _).trans_lt
  exact (add_lt_add_of_le_of_lt (by rw [er]; exact h g) (h' g)).trans_eq (add_halves ε)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
public lemma URep.coeff_mem_of_all (X : URep G) (x y : X.Space) (f : C(G, ℂ))
    (hf : ∀ g, f g = ⟪x, X.act g y⟫_ℂ) {P : Submodule ℂ C(G, ℂ)}
    (h : ∀ i j, X.coeff i j ∈ P) : f ∈ P := by
  have e : f = ∑ i, ∑ j, (y j * star (x i)) • X.coeff i j := by
    ext g
    rw [hf]
    change ⟪x, Matrix.toLpLin 2 2 (X.ρ g) y⟫_ℂ = _
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  exact P.sum_mem fun i _ ↦ P.sum_mem fun j _ ↦ P.smul_mem _ (h i j)

variable (G) in
public theorem dense_trig : Dense (trig G : Set C(G, ℂ)) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨X, x, y, h⟩ := approx_urep f hε
  refine ⟨⟨_, (continuous_const (y := x)).inner (X.continuous_act y)⟩, ?_, ?_⟩
  · exact X.coeff_mem_of_all x y _ (fun _ ↦ rfl)
      (fun i j ↦ Submodule.subset_span ⟨X, i, j, rfl⟩)
  · rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    exact h

public lemma urep_separate {g : G} {S : Set G} (hS : IsClosed S) (hg : g ∉ S) :
    ∃ X : URep G, ∀ k ∈ S, X.ρ g ≠ X.ρ k := by
  obtain ⟨f, hg, hS', -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := g)) hS (by simpa)
  obtain ⟨X, x, y, h⟩ := approx_urep ⟨_, Complex.continuous_ofReal.comp f.continuous⟩
    (ε := 1/2) (by norm_num)
  refine ⟨X, fun k hk e ↦ ?_⟩
  have e' : X.act g = X.act k := by rw [X.act_apply, X.act_apply, e]
  have hl : ‖(f g : ℂ) - f k‖ < 1 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪x, X.act g y⟫_ℂ _).trans_lt
    refine lt_of_lt_of_eq ?_ (add_halves _)
    refine add_lt_add (h g) ?_
    rw [norm_sub_rev, e']
    exact h k
  rw [hg (by rfl), hS' hk] at hl
  simp at hl

public theorem exists_urep_separates {g h : G} (hne : g ≠ h) :
    ∃ X : URep G, X.ρ g ≠ X.ρ h := by
  obtain ⟨X, hX⟩ := urep_separate (isClosed_singleton (x := h))
    (show g ∉ ({h} : Set G) from hne)
  exact ⟨X, hX h rfl⟩

variable (G) in
/-- Faithful unitary representation for a compact group with no small subgroups. -/
public theorem exists_urep_injective [IsLie G] : ∃ X : URep G, Function.Injective X.ρ := by
  obtain ⟨U, hU, h⟩ := IsLie.nss (G := G)
  obtain ⟨X, hX⟩ := urep_separate isOpen_interior.isClosed_compl
    (not_not.mpr (mem_interior_iff_mem_nhds.mpr hU))
  refine ⟨X, X.ρ.ker_eq_bot_iff.mp (h _ fun g hg ↦ interior_subset ?_)⟩
  by_contra hn
  exact hX g hn (X.ρ.map_one.trans hg.symm)

end OAI.NumberTheory.Langlands
