module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelGeometryAPI
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCylRules.CylAPI
public import OAI.NumberTheory.Langlands.GoodContact
public import OAI.NumberTheory.Langlands.TimeGroup.Marginal
import OAI.NumberTheory.Langlands.MotionDensity
import OAI.NumberTheory.Langlands.Intrinsic
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Intersection
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Calibration

/-!
# Orbit geometry and compactness input

Proofs using Motion. The prime distribution horizon gives richness
by taking ratios in translated open sets. Contact and its marginal
are taken as input.
-/

public section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower Level _root_.Filter _root_.Topology

namespace Ground

private theorem unbounded (G : Ground) [G.Places] [G.OrbitRules]
    (χ : G.Pt) (C : Set G.Z) (h : IsCompact C) :
    ∃ z ∉ C, z • χ = χ := by
  obtain ⟨R, hR⟩ := (h.image continuous_fst.toAdd).bddAbove
  suffices ∃ z : G.Z, z • χ = χ ∧ R < z.1.toAdd by
    obtain ⟨z, hz, hz'⟩ := this
    exact ⟨z, fun e => hz'.not_ge (hR ⟨z, e, rfl⟩), hz⟩
  cases h : G.place χ with
  | none =>
    obtain ⟨t, ht⟩ := exists_gt R
    obtain ⟨z, hz, rfl⟩ := OrbitRules.time_infinite χ h t
    exact ⟨z, hz, ht⟩
  | some p =>
    obtain ⟨n, hn⟩ := exists_int_gt (R / Real.log p.val)
    obtain ⟨z, hz, ht⟩ := (OrbitRules.time_finite χ p h _).mpr ⟨n, rfl⟩
    exact ⟨z, hz, ht.symm ▸ (div_lt_iff₀ (log_prime_pos p)).mp hn⟩

end Ground

namespace Tower.Level

private theorem escape {B : Base} [B.R.NeutralTensor] {T : Tower B}
    (L : T.Level) [L.CompactLaws]
    (C : Set L.Pt) (h : IsCompact C) :
    ∃ χ : L.CompactPt, χ.pt ∉ C := by
  by_contra! bad
  let f (p : Nat.Primes) : L.CompactPt := L.compactPt p Classical.ofNonempty
  obtain ⟨x, -, hx⟩ := h.exists_mapClusterPt (u := fun p => (f p).pt)
    (f := cofinite) (le_principal_iff.mpr (mem_map.mpr
      (Eventually.of_forall (fun p => bad (f p)))))
  have he := hx.frequently ((L.open_ptOrbit x).mem_nhds (MulAction.mem_orbit_self ..))
  obtain ⟨p, z, hz⟩ := he.exists
  obtain ⟨q, ⟨w, hw⟩, hne⟩ := (he.and_eventually (eventually_cofinite_ne p)).exists
  have e : (f q).label = (f p).label := by
    refine (CompactPt.label_eq ..).mpr ⟨z * w⁻¹, CompactPt.pt_injective ?_⟩
    change (z * w⁻¹) • (f q).pt = (f p).pt
    rw [← hw, mul_smul, inv_smul_smul]
    exact hz
  exact hne (by simpa [f] using e)

end Tower.Level

namespace Tower

variable [HavePrimeDistribution] [HaveCompact]
variable {B : Base} [B.Valid] (T : Tower B) [T.Valid] [SecondCountableTopology T.K]

private theorem orbitRules : (Level.full (T := T)).ground.OrbitRules where
  t2 := inferInstance
  second := inferInstance
  continuous := inferInstance
  surjective := CompactPt.label_surjective
  compact := CompactPt.isCompact_label
  open_fiber := CompactPt.isOpen_label
  place_eq := CompactPt.label_eq
  separates _ h _ := PlacePt.eq_one_of_mem_D (K := T.K) h
  time_infinite χ h t := by
    change CompactPt.label χ = _ at h
    apply (CompactPt.times χ t).mp
    rw [h]; trivial
  time_finite χ p h t := by
    change CompactPt.label χ = _ at h
    refine (CompactPt.times χ t).symm.trans ?_
    rw [h, Place.ratEquiv_symm_some, Place.finite_times, FinPlace.q_rat]
    change t ∈ AddSubgroup.zmultiples (Real.log
      ((FinPlace.ratEquiv (FinPlace.ratEquiv.symm p)).val : ℝ)) ↔ _
    rw [Equiv.apply_symm_apply, AddSubgroup.mem_zmultiples_iff]
    simp [eq_comm]

private theorem separated : (Level.full (T := T)).ground.Separated where
  eq {x y d} ht hx hy := by
    have h := PlacePt.rational_eq_of_mem_D (K := T.K) (x := x) (y := y)
      (z := d) hx hy (show d.1.toAdd ≠ 0 from ht.ne')
    rw [PlacePt.rational_eq_label, PlacePt.rational_eq_label] at h
    exact Place.ratEquiv.symm.injective h

private theorem shrinking : (Level.full (T := T)).ground.Shrinking where
  tendsto {s} hs := by
    change s ∈ 𝓝 (1 : T.Z) at hs
    have hV : {k : T.K | (1, k) ∈ s} ∈ 𝓝 1 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hs
    filter_upwards [FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually
      (eventually_goodPrime hV)] with p hg χ hp
    have hx : PlacePt.rational (K := T.K) χ = FinPlace.ratEquiv.symm p :=
      (PlacePt.rational_eq_label _).trans (congrArg Place.ratEquiv.symm hp)
    rintro ⟨t, k⟩ he ht
    obtain rfl : t = 1 := ht
    exact hg χ hx k he


omit [HaveCompact] [SecondCountableTopology T.K] in
private theorem hits : TimeGroup.HorizonHits
    {d : T.Z | ∃ x : PlacePt T.K, d • x = x} := by
  intro U ho hn
  let π := ZF.subtype T.K (.id ℚ)
  have hn' : (π ⁻¹' U).Nonempty := hn.preimage (ZF.subtype_surjective _ _)
  filter_upwards [PrimeDistribution.hits _ (ho.preimage π.continuous) hn' univ_mem]
  rintro t ⟨_, -, z, ⟨-, x, -, hx⟩, hz⟩
  exact ⟨π z, ⟨x, hx⟩, hz⟩

open scoped Pointwise in
theorem rich : (Level.full (T := T)).arena.Rich := by
  let := orbitRules T
  refine ⟨Level.escape _, Ground.unbounded _, ?_⟩
  refine (hits T).dense_inv_mul_self.mono ?_
  rintro _ ⟨d, ⟨x, hx⟩, d', ⟨y, hy⟩, rfl⟩
  have e : d • x = x := by
    simpa using (congrArg (fun z => d • z) hx).symm
  exact ⟨d, d', ⟨x, e⟩, ⟨y, hy⟩, rfl⟩

theorem gameGeometry [HaveCylRules]
    [(Level.full (T := T)).ground.Marginal]
    [(Level.full (T := T)).ground.LambdaRules]
    [(Level.full (T := T)).ground.Vague] :
    (Level.full (T := T)).ground.Geometry := by
  have := orbitRules T
  have := separated T
  have := shrinking T
  exact ⟨inferInstance, Ground.intersectionRules _, Ground.calibrationRules _,
    inferInstance, inferInstance⟩

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open _root_.Filter _root_.Topology Set _root_.MeasureTheory Langlands.TimeGroup

theorem lambda_of_good (G : Ground)
    (h : ∀ χ, GoodContact {d | d • χ = χ} (G.contact χ))
    (equivariance : ∀ (z : G.Z) χ, G.contact (z • χ) =
      (G.contact χ).map (fun d => z * d * z⁻¹)) :
    G.LambdaRules where
  zero χ := (h χ).finite.zero
  finite χ _ hc hn := ((h χ).finite.lt_top hc hn).ne
  conj χ z := by rw [equivariance]; simp [div_eq_mul_inv]
  symmetry χ {f} hf := by
    have hfi : Measurable (fun d => f d⁻¹) := hf.comp measurable_inv
    have hs : Measurable (fun z : G.Z => ENNReal.ofReal (scale z)⁻¹) :=
      continuous_scale.measurable.inv.ennreal_ofReal
    have he : ∫⁻ d, f d⁻¹ ∂(G.contact χ).map (·⁻¹) = ∫⁻ d, f d ∂G.contact χ := by
      rw [lintegral_map hfi measurable_inv]
      simp
    rw [← he, (h χ).inv, lintegral_withDensity_eq_lintegral_mul _
      hs hfi]
    simp [scale_inv]
  fixes χ := (h χ).ae_mem
  positive {χ} _ _ he hn hs := ((h χ).pos he hn hs).ne'

theorem vague_of_open (G : Ground) [G.LambdaRules]
    (ho : ∀ χ : G.Pt, IsOpenMap fun z : G.Z => z • χ) : G.Vague where
  duration {a} hc h1 := by
    refine continuous_iff_continuousAt.mpr fun χ => ?_
    have le := (ho χ).nhds_le 1
    rw [one_smul] at le
    refine Tendsto.mono_left ?_ le
    rw [tendsto_map'_iff]
    have meas (z : G.Z) : Measurable (fun d => z * d / z) := by fun_prop
    simp only [Function.comp_def, Ground.duration, ← LambdaRules.conj χ,
      lintegral_map hc.measurable.ennreal_ofReal (meas _)]
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G.Z)
    let S := (fun p : G.Z × G.Z => p.1⁻¹ * p.2 * p.1) '' (K ×ˢ a.carrier)
    have hs : IsCompact S := (hK.prod a.isCompact).image (by fun_prop)
    have hs1 : 1 ∉ S := by
      rintro ⟨⟨z, u⟩, ⟨-, hu⟩, hz⟩
      have hz' : u = 1 := by
        simpa [div_eq_mul_inv, mul_assoc] using congrArg (fun d => z * d / z) hz
      subst u
      exact h1 hu
    have support : HasCompactSupport a.height :=
      .of_support_subset_isCompact a.isCompact a.support_subset
    obtain ⟨M, hm⟩ := support.exists_bound_of_continuous hc
    apply tendsto_lintegral_filter_of_dominated_convergence
      (S.indicator (fun _ => ENNReal.ofReal M))
    · exact Eventually.of_forall fun z => hc.measurable.ennreal_ofReal.comp (meas z)
    · filter_upwards [hKn] with z hz
      refine Eventually.of_forall fun d => ?_
      by_cases h : a (z * d / z) = 0
      · simp [h]
      have hd : d ∈ S := ⟨(z, _), ⟨hz, a.support_subset h⟩, by simp [div_eq_mul_inv, mul_assoc]⟩
      rw [indicator_of_mem hd]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hm _))
    · rw [lintegral_indicator hs.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (LambdaRules.finite χ hs hs1)
    · refine Eventually.of_forall fun d => ?_
      simpa [Function.comp_def] using (((ENNReal.continuous_ofReal.comp hc).comp
        (show Continuous (fun z => z * d / z) by fun_prop)).tendsto 1)


open scoped ENNReal

theorem marginal_of_pos (G : Ground) [G.Places]
    (hm : ∀ χ, ((G.contact χ).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
      positiveMarginal (Place.ratEquiv.symm (G.place χ)).period) :
    G.Marginal := by
  have formula (χ) (μ : Measure ℝ)
      (hμ : positiveMarginal (Place.ratEquiv.symm (G.place χ)).period = μ.restrict (Ioi 0))
      {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ∀ x, x ≤ 0 → f x = 0) :
      ∫⁻ d, f d.1.toAdd ∂G.contact χ = ∫⁻ t, f t ∂μ := by
    have hs : Function.support f ⊆ Ioi 0 := fun t ht => lt_of_not_ge fun hn => ht (h t hn)
    rw [← lintegral_map hf continuous_fst.toAdd.measurable,
      ← setLIntegral_eq_of_support_subset hs, hm, hμ,
      setLIntegral_eq_of_support_subset hs]
  constructor
  · intro f hf h p χ hp
    let L := Real.log p.val
    have hL : 0 < L := log_prime_pos p
    have he : (Place.ratEquiv.symm (G.place χ)).period = L := by
      rw [hp, Place.ratEquiv_symm_some, Place.finite_period, FinPlace.q_rat]
      change Real.log ((FinPlace.ratEquiv (FinPlace.ratEquiv.symm p)).val : ℝ) = L
      rw [Equiv.apply_symm_apply]
    rw [formula χ _ ((congrArg positiveMarginal he).trans (positiveMarginal_pos hL)) hf h,
      lintegral_smul_measure, smul_eq_mul, ENNReal.tsum_mul_left]
    congr 1
    have hi : Function.Injective (fun n : ℤ => (n : ℝ) * L) :=
      fun _ _ e => Int.cast_injective (mul_right_cancel₀ hL.ne' e)
    rw [lintegral_countable _ (grid_countable hL), grid_pos hL,
      ← (Equiv.ofInjective _ hi).tsum_eq]
    simp [L]
  · intro f hf h χ hp
    have he : (Place.ratEquiv.symm (G.place χ)).period = 0 := by rw [hp]; rfl
    rw [formula χ _ ((congrArg positiveMarginal he).trans positiveMarginal_zero) hf h,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
    apply lintegral_congr
    intro x
    exact mul_comm _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
