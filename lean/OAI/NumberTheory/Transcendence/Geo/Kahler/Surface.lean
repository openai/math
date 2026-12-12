module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalHodge

/-!
# Kähler on compact Riemann surfaces

Every compact Riemann surface is Kähler: take finitely many smooth
functions whose (1,0)-gradients distinguish tangents, form a positive
(1,1)-form by sums of squares. Closedness automatic.

We also deduce the harmonic conjugate theorem for periods of 1-forms
(more generally on compact Kähler manifolds).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Form Set Filter Topology
open scoped ComplexOrder ComplexConjugate
open Complex (I)

/- Expose sums-of-squares positivity, closely following the calculation
in Projective (private there; immutable module). -/

section
variable {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E]

omit [NormedSpace ℂ E] in
lemma eval_cov (v : Fin 1 → E) (ℓ : Cov E) :
    Ext.eval v (Ext.ι ℓ) = ℓ (v 0) := by
  rw [Ext.eval_succ]; simp

omit [NormedSpace ℂ E] in
lemma eval_product {a : Ext E} (ha : a.HasDeg 1) (b : Ext E) (v w : E) :
    Ext.eval ![v,w] (a * b) =
      Ext.eval ![v] a * Ext.eval ![w] b - Ext.eval ![w] a * Ext.eval ![v] b := by
  obtain ⟨ℓ,rfl⟩ := ha.exists_ι
  rw [Ext.eval_ι_mul, eval_cov, eval_cov, Fin.sum_univ_two]
  have h (c : Fin 1 → E) : c = ![c 0] := by ext i; fin_cases i; rfl
  rw [h (fun j => ![v,w] ((0 : Fin 2).succAbove j)),
    h (fun j => ![v,w] ((1 : Fin 2).succAbove j))]
  simp [sub_eq_add_neg]

lemma positive_sum (t : ι → Ext E) (ht : ∀ i, (t i).HasDeg 1)
    (hw : ∀ i, weil (t i) = I • t i)
    (detect : ∀ v, (∀ i, Ext.eval ![v] (t i) = 0) → v = 0) :
    Positive ((-I) • ∑ i, Ext.bar (t i) * t i) := by
  rw [Finset.smul_sum]
  constructor
  · exact Ext.hasDeg_sum (fun i _ => ((ht i).bar.mul (ht i)).smul _)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Ext.bar_smul, map_mul, Ext.bar_bar, (ht i).comm (ht i).bar, smul_smul]
    simp
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_mul, hw, weil_def, ← Ext.bar_pull, ← weil_def, hw, Ext.bar_smul,
      smul_mul_assoc, mul_smul_comm]
    simp [smul_smul]
  intro v hv
  have term i : Ext.eval ![v,J v] ((-I) • (Ext.bar (t i) * t i)) =
      2 * (Complex.normSq (Ext.eval ![v] (t i)) : ℂ) := by
    have h := congrArg (Ext.eval ![v]) (hw i)
    rw [weil_def, Ext.eval_pull, map_smul, smul_eq_mul,
      show (fun j => J (![v] j)) = ![J v] by ext j; fin_cases j; rfl] at h
    rw [map_smul, smul_eq_mul, eval_product (ht i).bar, Ext.eval_bar, Ext.eval_bar, h,
      map_mul, Complex.conj_I, ← Complex.mul_conj]
    linear_combination -2 * (Ext.eval ![v] (t i)) * conj (Ext.eval ![v] (t i)) * Complex.I_mul_I
  rw [map_sum]
  simp_rw [term]
  obtain ⟨i,hi⟩ := not_forall.mp (mt (detect v) hv)
  exact Finset.sum_pos'
    (fun _ _ => mul_nonneg zero_le_two ⟨Complex.normSq_nonneg _, rfl⟩)
    ⟨i, Finset.mem_univ _, mul_pos zero_lt_two ⟨Complex.normSq_pos.mpr hi,rfl⟩⟩

end

variable {X : Type*} [TopologicalSpace X] [Plots X]

lemma chart_one {x : X} (hd : HasDim x 1) : ∃ e : Chart X ℂ, x ∈ e.source := by
  obtain ⟨c,hc⟩ := hd
  let L : Cn 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique _ _ _
  exact ⟨c.trans (Chart.ofCLE L), by simp [hc]⟩

variable [T2Space X]

private def Good (f : X → ℂ) (x : X) : Prop :=
  ∃ e : Chart X ℂ, x ∈ e.source ∧ f =ᶠ[𝓝 x] e

private lemma exists_good {x : X} (hd : HasDim x 1) :
    ∃ f : X → ℂ, (∀ y, SmoothAt f y) ∧ ∀ᶠ y in 𝓝 x, Good f y := by
  obtain ⟨e,h⟩ := chart_one hd
  obtain ⟨b,hb,hs,_,_,he⟩ := e.exists_bump h (e.open_source.mem_nhds h)
  refine ⟨fun y => b y * e y, fun y => ?_, ?_⟩
  · by_cases hy : y ∈ tsupport b
    · exact (hb y).ofReal.mul (e.smoothAt (hs hy))
    · refine (regAt_const (c := (0 : ℂ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      rw [hz]; simp
  · filter_upwards [e.open_source.eventually_mem h, eventually_eventually_nhds.mpr he]
      with y hy hb'
    exact ⟨e,hy,hb'.mono fun _ hz => by simp [hz]⟩

omit [T2Space X] in
private lemma detect [CManifold X] {f : X → ℂ}
    {hf : SmoothOn f (⊤ : TopologicalSpace.Opens X)} {n : ℕ}
    (g : Chart X (Cn n)) {y} (hy : y ∈ g.target) (h : Good f (g.symm y)) (v : Cn n)
    (hv : Ext.eval ![v] ((del (ofFun f hf)).eval g.symm y) = 0) :
    v = 0 := by
  obtain ⟨e,he,hf'⟩ := h
  let c := g.symm.trans e
  have hc : y ∈ c.source := by rw [RegChart.trans_source]; exact ⟨hy,he⟩
  have eq : f ∘ g.symm =ᶠ[𝓝 y] c := hf'.comp_tendsto (g.symm.continuousAt hy)
  rw [eval_del_ofFun (g.symm.regAt hy) (tests_chart g hy), eq.fderiv_eq,
    (c.regAt hc).isPlus_fderiv.plus_eq, eval_cov] at hv
  exact (c.fderivEquiv hc).injective (by rw [map_zero]; exact hv)

variable [CompactSpace X]

lemma nonempty_surface (hd : PureDim X 1) : Nonempty (KForm X) := by
  have := hd.cManifold
  choose f hf hg using fun x => exists_good (hd x)
  obtain ⟨s,-,hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | Good (f x) y})
    (fun x _ => hg x)
  let a (i : s) : Form X := del (ofFun (f i) (fun y _ => hf i y))
  let b := (-I) • ∑ i : s, bar (a i) * a i
  have ht (i) : (a i).HasType 1 0 := (hasType_ofFun _).del
  have hb : b.HasDeg 2 :=
    (hasDeg_sum fun i _ => (ht i).deg.bar.mul (ht i).deg).smul _
  refine ⟨⟨b, form_ext fun {n} e _ hy => ?_, ?_⟩⟩
  · rw [eval_zero]
    apply (hb.d.eval ..).eq_zero_of_lt
    rw [← Module.finrank_mul_finrank ℝ ℂ _, Complex.finrank_real_complex, cn_dim, ← pure_n hd e hy]
    norm_num
  · intro n e y hy
    unfold b
    simp only [eval_smul, eval_sum, eval_mul, eval_bar]
    refine positive_sum _ (fun i => (ht i).deg.eval ..) (fun i => ?_) ?_
    · rw [← eval_weilForm e hy, weilForm_eq, (ht i).weil_eq, sub_zero,
        zpow_one, eval_smul]
    · intro v hv
      obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hs (mem_univ (e.symm y)))
      exact detect e hy h v (hv ⟨x,hx⟩)

/-- Pick a Kähler form on a compact Riemann surface. -/
def surface (hd : PureDim X 1) : KForm X :=
  Classical.choice (nonempty_surface hd)

lemma KForm.exists_hol_one [CManifold X] (τ : KForm X)
    {α : Form X} (ha : α.HasDeg 1) (hc : d α = 0) (hr : bar α = α) :
    ∃ β f : Form X, β.HasType 1 0 ∧ d β = 0 ∧ f.HasDeg 0 ∧ bar f = f ∧
      β + bar β = α + d f := by
  let P := τ.P α
  have hd : P.HasDeg 1 := τ.P_deg ha
  have hb : bar P = P := (τ.P_bar α).symm.trans (congrArg _ hr)
  have hk := τ.K_deg ha
  refine ⟨hproj 1 P, - (2⁻¹ : ℂ) • (τ.K α + bar (τ.K α)),
    hd.type_hproj _, τ.d_harmonic (τ.harmonic_hproj _ (τ.P_mem α)),
    (hk.add hk.bar).smul _, ?_, ?_⟩
  · rw [bar_smul, map_add, bar_bar, map_neg, map_inv₀, map_ofNat, add_comm]
  trans P
  · have h := biproj_bar 0 1 P
    rw [hb, biproj_apply, zero_add, hd.proj_self, biproj_apply, add_zero, hd.proj_self] at h
    rw [← h, add_comm]
    simpa [show Finset.Icc (0:ℤ) 1 = {0,1} by decide] using hd.sum_hproj
  · rw [map_smul, map_add, d_bar, τ.d_K_closed hc, map_sub, hr, hb, ← two_smul ℂ,
      smul_smul, neg_mul, inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0), neg_one_smul]
    dsimp [P]
    abel

end OAI.NumberTheory.Transcendence.Analytic.Kahler
