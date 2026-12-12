module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDiskTests
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm
import OAI.NumberTheory.Transcendence.Groups.RSys.Stable

/-!
# Hodge gauges on unipotent power covers

A holomorphic gauge on one power cover determines one on every unipotent
power cover. After removing the unipotent exponential, average the original
gauge over the unit translates. The resulting periodic gauge descends and
extends holomorphically over the puncture.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open BoundaryDisk Filter Groups Matrix
open scoped Matrix.Norms.Elementwise Topology

variable {n : Type} [Fintype n] [DecidableEq n]

lemma tendsto_qCover {d : ℕ} (hd : 0 < d) : Tendsto (qCover d) highIm (𝓝 0) :=
  (Function.Periodic.qParam_tendsto (by exact_mod_cast hd)).mono_right nhdsWithin_le_nhds

private lemma qCover_periodic {d : ℕ} (hd : 0 < d) :
    Function.Periodic (qCover d) d := by
  intro z
  unfold qCover Function.Periodic.qParam
  push_cast
  rw [mul_add, add_div, mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne'),
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma tendsto_div_nat {e : ℕ} (he : 0 < e) :
    Tendsto (fun z : ℂ => z / e) highIm highIm := by
  apply tendsto_comap_iff.mpr
  simp only [Function.comp_def, Complex.div_natCast_im]
  exact tendsto_comap.atTop_div_const (by positivity)

private lemma exists_analytic_periodic_descent_scalar {f : ℂ → ℂ} {a : ℂ}
    (hper : Function.Periodic f 1)
    (hdiff : ∀ᶠ z in highIm, DifferentiableAt ℂ f z)
    (ht : Tendsto f highIm (𝓝 a)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ z, g (qCover 1 z) = f z := by
  have hperiod : Function.Periodic f ((1 : ℝ) : ℂ) := by simpa using hper
  have hpos : (0 : ℝ) < 1 := zero_lt_one
  let g := Function.Periodic.cuspFunction 1 f
  have hbound : BoundedAtFilter highIm f := ht.isBigO_one ℝ
  have hzero : DifferentiableAt ℂ g 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero hpos hperiod hdiff hbound
  have hnear := Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero
    hpos hperiod hdiff
  refine ⟨g, Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_, ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp hnear] with q hq
    by_cases h : q = 0
    · exact h ▸ hzero
    · exact hq h
  · intro z
    simpa only [g, qCover, Nat.cast_one] using
      Function.Periodic.eq_cuspFunction one_ne_zero hperiod z

private lemma exists_analytic_periodic_descent {f : ℂ → Matrix n n ℂ}
    (hper : Function.Periodic f 1)
    (hdiff : ∀ᶠ z in highIm, DifferentiableAt ℂ f z)
    (ht : Tendsto f highIm (𝓝 1)) :
    ∃ g : ℂ → Matrix n n ℂ,
      AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧ ∀ z, g (qCover 1 z) = f z := by
  have h (i j : n) := exists_analytic_periodic_descent_scalar
    (f := fun z => f z i j)
    (by intro z; dsimp; rw [hper z])
    (hdiff.mono fun _ hz => differentiableAt_pi.mp (differentiableAt_pi.mp hz i) j)
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j)
  choose g hg hfg using h
  let G (q : ℂ) := Matrix.of fun i j => g i j q
  have hG : AnalyticAt ℂ G 0 := analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr (hg i))
  have hcomp : ∀ z, G (qCover 1 z) = f z := fun z => Matrix.ext fun i j => hfg i j z
  refine ⟨G, hG, ?_, hcomp⟩
  have hlim := hG.continuousAt.tendsto.comp (tendsto_qCover (d := 1) Nat.zero_lt_one)
  rw [show G ∘ qCover 1 = f from funext hcomp] at hlim
  exact tendsto_nhds_unique hlim ht

private abbrev mapSubspace (A : Matrix n n ℂ) (P : Submodule ℂ (n → ℂ)) :=
  P.map A.mulVecLin

omit [DecidableEq n] in
private lemma mapSubspace_mul (A B : Matrix n n ℂ) (P : Submodule ℂ (n → ℂ)) :
    mapSubspace A (mapSubspace B P) = mapSubspace (A * B) P := by
  unfold mapSubspace
  rw [mulVecLin_mul, Submodule.map_comp]

private lemma mapSubspace_one (P : Submodule ℂ (n → ℂ)) :
    mapSubspace 1 P = P := by
  unfold mapSubspace
  rw [mulVecLin_one, Submodule.map_id]

private lemma mapSubspace_eq_of_le {A B : Matrix n n ℂ} {P : Submodule ℂ (n → ℂ)}
    (ha : A.det ≠ 0) (hle : mapSubspace A P ≤ mapSubspace B P) :
    mapSubspace A P = mapSubspace B P := by
  apply Submodule.eq_of_le_of_finrank_le hle
  have h : mapSubspace A⁻¹ (mapSubspace A P) = P := by
    rw [mapSubspace_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), mapSubspace_one]
  exact (Submodule.finrank_map_le _ _).trans <|
    (congrArg (fun Q : Submodule ℂ (n → ℂ) => Module.finrank ℂ Q) h).symm.le.trans
      (Submodule.finrank_map_le _ _)

private structure UpperHalfPlaneGauge (W G : Fil n) (J : ℂ → Fil n)
    (f : ℂ → Matrix n n ℂ) : Prop where
  tendsto_one : Tendsto f highIm (𝓝 1)
  differentiable : ∀ᶠ z in highIm, DifferentiableAt ℂ f z
  preserves_weight : ∀ᶠ z in highIm, ∀ p, MatStable (f z) (W p)
  map_hodge : ∀ᶠ z in highIm, ∀ p, mapSubspace (f z) (G p) = J z p

private lemma UpperHalfPlaneGauge.exists_period_one
    {W G : Fil n} {J : ℂ → Fil n} {f : ℂ → Matrix n n ℂ}
    (h : UpperHalfPlaneGauge W G J f) {d : ℕ} (hd : 0 < d)
    (hJ : ∀ᶠ z in highIm, J (z + 1) = J z) (hf : Function.Periodic f d) :
    ∃ g : ℂ → Matrix n n ℂ, UpperHalfPlaneGauge W G J g ∧ Function.Periodic g 1 := by
  have hshift (k : ℕ) : ∀ᶠ z in highIm, J (z + k) = J z := by
    induction k with
    | zero => simp
    | succ k ih =>
      filter_upwards [(tendsto_add_nat_highIm k).eventually hJ, ih] with z hz hi
      rw [Nat.cast_succ, ← add_assoc, hz, hi]
  have hcarry (k : ℕ) : ∀ᶠ z in highIm, ∀ p, mapSubspace (f (z + k)) (G p) = J z p := by
    filter_upwards [(tendsto_add_nat_highIm k).eventually h.map_hodge, hshift k] with z hp hz
    simpa only [hz] using hp
  let g (z : ℂ) := (d : ℂ)⁻¹ • ∑ k ∈ Finset.range d, f (z + k)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht : Tendsto g highIm (𝓝 1) := by
    have hsum := (tendsto_finsetSum (Finset.range d)
      (fun k _ => h.tendsto_one.comp (tendsto_add_nat_highIm k))).const_smul (d : ℂ)⁻¹
    rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ hd'] at hsum
  refine ⟨g, ⟨ht, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [(eventually_all_finset (Finset.range d)).mpr
      (fun k _ => (tendsto_add_nat_highIm k).eventually h.differentiable)] with z hz
    exact (DifferentiableAt.fun_sum (fun k hk =>
      (hz k hk).comp z (differentiableAt_id.add_const _))).const_smul (d : ℂ)⁻¹
  · filter_upwards [(eventually_all_finset (Finset.range d)).mpr
      (fun k _ => (tendsto_add_nat_highIm k).eventually h.preserves_weight)] with z hz
    exact fun p => (show MatStable _ (W p) from
      (matStabilizer _).sum_mem fun k hk => hz k hk p).smul _
  · have hdet : ∀ᶠ z in highIm, (g z).det ≠ 0 := by
      have hdet := ((continuous_id.matrix_det).tendsto (1 : Matrix n n ℂ)).comp ht
      simp only [Function.comp_def, id_eq, det_one] at hdet
      exact hdet.eventually (isOpen_compl_singleton.mem_nhds (show (1 : ℂ) ≠ 0 from one_ne_zero))
    filter_upwards [hdet, (eventually_all_finset (Finset.range d)).mpr
      (fun k _ => hcarry k)] with z hz hc
    intro p
    have h₀ : mapSubspace (f z) (G p) = J z p := by simpa using hc 0 (Finset.mem_range.mpr hd) p
    rw [← h₀]
    apply mapSubspace_eq_of_le hz
    rw [h₀]
    rintro _ ⟨x, hx, rfl⟩
    rw [mulVecLin_apply]
    dsimp only [g]
    rw [smul_mulVec, sum_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
    rw [← hc k hk p]
    exact ⟨x, hx, rfl⟩
  · intro z
    have hsum := Finset.sum_range_succ' (fun k : ℕ => f (z + k)) d
    rw [Finset.sum_range_succ, hf z, Nat.cast_zero, add_zero] at hsum
    simpa only [g, Nat.cast_succ, add_assoc, add_comm (1 : ℂ)] using
      congrArg ((d : ℂ)⁻¹ • ·) (add_right_cancel hsum.symm)

private def exponentialTransport (N : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (z • N)

private lemma exponentialTransport_add (N : Matrix n n ℂ) (x y : ℂ) :
    exponentialTransport N (x + y) = exponentialTransport N x * exponentialTransport N y := by
  unfold exponentialTransport
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl _).smul_left _).smul_right _

private lemma exponentialTransport_zero (N : Matrix n n ℂ) : exponentialTransport N 0 = 1 := by
  simp [exponentialTransport, NormedSpace.exp_zero]

private theorem hasLimitHodgeFiltration_of_power
    {N T : Matrix n n ℂ} {W G : Fil n} {F : ℂ → Fil n} {d e : ℕ}
    (h : HasLimitHodgeFiltration N W F d G) (hd : 0 < d)
    (hstep : ∀ᶠ z in highIm, ∀ p, F (z + 1) p = (F z p).map T.mulVecLin)
    (he : 0 < e) (hpow : NormedSpace.exp ((e : ℂ) • N) = T ^ e) :
    HasLimitHodgeFiltration N W F e G := by
  let J (z : ℂ) (p : ℤ) := mapSubspace (exponentialTransport N (-z)) (F z p)
  have hiterate (k : ℕ) : ∀ᶠ z in highIm, ∀ p,
      F (z + k) p = mapSubspace (T ^ k) (F z p) := by
    induction k with
    | zero => simp [mapSubspace_one]
    | succ k ih =>
      filter_upwards [(tendsto_add_nat_highIm k).eventually hstep, ih] with z hz hi
      intro p
      rw [Nat.cast_succ, ← add_assoc, hz, hi]
      change mapSubspace T (mapSubspace (T ^ k) (F z p)) = _
      rw [mapSubspace_mul, pow_succ']
  have hJ : ∀ᶠ z in highIm, J (e * (z + 1)) = J (e * z) := by
    filter_upwards [(tendsto_nat_mul_highIm he).eventually (hiterate e)] with z hz
    funext p
    dsimp [J]
    rw [mul_add, mul_one, hz, mapSubspace_mul, ← hpow]
    change mapSubspace (exponentialTransport N (-(↑e * z + ↑e)) * exponentialTransport N ↑e) _ = _
    rw [← exponentialTransport_add, neg_add, neg_add_cancel_right]
  obtain ⟨g, hg, hg₀, hw, hF⟩ := h
  let f (z : ℂ) := g (qCover d (e * z))
  have ht := (tendsto_qCover hd).comp (tendsto_nat_mul_highIm he)
  have hf : UpperHalfPlaneGauge W G (fun z => J (e * z)) f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hg₀]
      exact hg.continuousAt.tendsto.comp ht
    · filter_upwards [ht.eventually
        (Complex.analyticAt_iff_eventually_differentiableAt.mp hg)] with z hz
      exact hz.comp z ((Function.Periodic.differentiable_qParam (e * z)).comp z
        (differentiableAt_id.const_mul _))
    · exact (ht.eventually hw).mono fun _ hz p => matStable_iff_map_le.mpr (hz p)
    · filter_upwards [(tendsto_nat_mul_highIm he).eventually hF] with z hz
      intro p
      dsimp only [J]
      rw [hz p]
      change _ = mapSubspace _ (mapSubspace (exponentialTransport N (e * z) * _) _)
      rw [mapSubspace_mul, ← mul_assoc, ← exponentialTransport_add, neg_add_cancel,
        exponentialTransport_zero, one_mul]
  have hper : Function.Periodic f d := by
    intro z
    dsimp [f]
    rw [mul_add, (qCover_periodic hd).nat_mul e (e * z)]
  obtain ⟨k, hk, hper_k⟩ := hf.exists_period_one hd hJ hper
  obtain ⟨a, ha, ha₀, hae⟩ := exists_analytic_periodic_descent
    hper_k hk.differentiable hk.tendsto_one
  refine ⟨a, ha, ha₀, ?_, ?_⟩
  · have hpos : (0 : ℝ) < 1 := zero_lt_one
    have hp := (Function.Periodic.invQParam_tendsto hpos).eventually hk.preserves_weight
    filter_upwards [eventually_nhdsWithin_iff.mp (hp.and self_mem_nhdsWithin)] with q hq p
    by_cases hq₀ : q = 0
    · simp [hq₀, ha₀]
    · have hvalues := (hq hq₀).1 p
      rw [← hae, qCover, Nat.cast_one, Function.Periodic.qParam_right_inv hpos.ne' hq₀] at hvalues
      exact hvalues.map_le
  · have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    filter_upwards [(tendsto_div_nat he).eventually hk.map_hodge] with z hz
    rw [mul_div_cancel₀ _ he'] at hz
    intro p
    have hq : qCover e z = qCover 1 (z / e) := by
      simp [qCover, Function.Periodic.qParam, mul_div_assoc]
    change _ = mapSubspace (exponentialTransport N z * a (qCover e z)) _
    rw [hq, hae, ← mapSubspace_mul, hz]
    dsimp only [J]
    rw [mapSubspace_mul, ← exponentialTransport_add, add_neg_cancel,
      exponentialTransport_zero, mapSubspace_one]

/-- A Hodge gauge on one positive power cover extends to every cover with
unipotent monodromy. -/
theorem HasLimitHodgeFiltration.of_unipotentCover
    {T : Matrix n n ℂ} {W G : Fil n} {F : ℂ → Fil n} {d e : ℕ}
    (h : HasLimitHodgeFiltration (logarithm T) W F d G) (hd : 0 < d)
    (step : ∀ᶠ z in highIm, ∀ p, F (z + 1) p = (F z p).map T.mulVecLin)
    (he : IsUnipotentCover T e) : HasLimitHodgeFiltration (logarithm T) W F e G :=
  hasLimitHodgeFiltration_of_power h hd step he.pos he.exp_logarithm

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
