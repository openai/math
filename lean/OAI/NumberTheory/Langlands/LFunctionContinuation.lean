module

public import OAI.NumberTheory.Langlands.EulerData.LFuncEuler

/-!
# Meromorphic continuation and algebra of L-functions

Agreement with the Euler product anywhere in a half-plane of convergence determines
the continuation. Continuation is preserved by products, conjugation, translation
and deleting finitely many factors. We also give corresponding API for FE.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Topology ComplexConjugate

/-- Identity theorem with a MerUnits function on one side. -/
lemma MerUnits.eqOn_preconnected {f : MerUnits} {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (hg : MeromorphicNFOn g U)
    {z : ℂ} (hz : z ∈ U) (h : f =ᶠ[𝓝[≠] z] g) :
    Set.EqOn f g U := by
  let d (s : ℂ) := f s - g s
  have hd : MeromorphicOn d U :=
    fun s hs ↦ (f.meromorphic s).sub (hg hs).meromorphicAt
  have hdz : meromorphicOrderAt d z = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (h.mono fun _ ↦ sub_eq_zero.mpr)
  intro s hs
  have hds : meromorphicOrderAt d s = ⊤ := by
    by_contra hn
    exact hd.meromorphicOrderAt_ne_top_of_isPreconnected hU hs hz hn hdz
  exact Mer.apply_eq (f := f.val)
    ((meromorphicOrderAt_eq_top_iff.mp hds).mono fun _ ↦ sub_eq_zero.mp) (hg hs)

namespace EulerData

variable {K : Type} [Field K] [NumberField K]
variable {D E : EulerData K} {a : ℝ} {s : ℂ} {f g : MerUnits}

lemma Continues.unique (h : D.Continues f) (h' : D.Continues g) : f = g :=
  MerUnits.ext_right (h.eventuallyEq.trans h'.eventuallyEq.symm)

lemma Continues.hasContinuation (h : D.Continues f) : D.HasContinuation := ⟨f, h⟩

lemma Continues.L_eq (h : D.Continues f) : D.L = f :=
  h.hasContinuation.continues.unique h

lemma HasContinuation.exists_growth (h : D.HasContinuation) : ∃ a, D.HasGrowth a :=
  h.continues.exists_growth

lemma HasContinuation.eventuallyEq (h : D.HasContinuation) :
    D.L =ᶠ[comap Complex.re atTop] D.eulerProduct := h.continues.eventuallyEq

private lemma eq_aux (ha : D.HasGrowth a) {z : ℂ} (hz : a + 1 < z.re)
    (h : f =ᶠ[𝓝[≠] z] D.eulerProduct) (hs : a + 1 < s.re) :
    f s = D.eulerProduct s := by
  have hc : Convex ℝ {t : ℂ | a + 1 < t.re} :=
    convex_halfSpace_gt Complex.reLm.isLinear _
  exact MerUnits.eqOn_preconnected hc.isPreconnected
    (fun _ ht ↦ (ha.analyticAt_eulerProduct ht).meromorphicNFAt) hz h hs

lemma continues_of_eventuallyEq (ha : D.HasGrowth a) {z : ℂ} (hz : a + 1 < z.re)
    (h : f =ᶠ[𝓝[≠] z] D.eulerProduct) : D.Continues f :=
  ⟨⟨a, ha⟩, (tendsto_comap.eventually (eventually_gt_atTop (a+1))).mono
    fun _ ↦ eq_aux ha hz h⟩

lemma Continues.apply (h : D.Continues f) (ha : D.HasGrowth a) (hs : a + 1 < s.re) :
    f s = D.eulerProduct s := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_comap.mp h.eventuallyEq)
  obtain ⟨c, hc⟩ := exists_gt (max (a+1) b)
  obtain ⟨hc₁, hc₂⟩ := max_lt_iff.mp hc
  have hc₂' : b < (c : ℂ).re := hc₂
  refine eq_aux ha (z := c) hc₁ ?_ hs
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hc₂')]
  exact fun t ht ↦ hb _ ht.le t rfl

namespace HasContinuation

lemma L_apply (h : D.HasContinuation) (ha : D.HasGrowth a) (hs : a + 1 < s.re) :
    D.L s = D.eulerProduct s := h.continues.apply ha hs

lemma hasProd (h : D.HasContinuation) (ha : D.HasGrowth a) (hs : a + 1 < s.re) :
    HasProd (fun v ↦ D.localFinite v s) (D.L s) := by
  rw [h.L_apply ha hs]; exact ha.hasProd hs

lemma L_ne_zero (h : D.HasContinuation) (ha : D.HasGrowth a) (hs : a + 1 < s.re) :
    D.L s ≠ 0 := by rw [h.L_apply ha hs]; exact ha.eulerProduct_ne_zero hs

lemma ord_L (h : D.HasContinuation) (ha : D.HasGrowth a) (hs : a + 1 < s.re) :
    D.L.ord s = 0 :=
  (MerUnits.ord_eq_zero_iff ..).mpr (h.L_ne_zero ha hs)

lemma eventually_L_ne_zero (h : D.HasContinuation) :
    ∀ᶠ z in comap Complex.re atTop, D.L z ≠ 0 := by
  obtain ⟨a, ha⟩ := h.exists_growth
  exact (tendsto_comap.eventually (eventually_gt_atTop (a+1))).mono fun _ ↦ h.L_ne_zero ha

lemma tendsto_L (h : D.HasContinuation) : Tendsto D.L (comap Complex.re atTop) (𝓝 1) := by
  obtain ⟨_, ha⟩ := h.exists_growth
  exact ha.tendsto_eulerProduct.congr' h.eventuallyEq.symm

lemma logDeriv_L (h : D.HasContinuation) (ha : D.HasGrowth a) (hs : a + 1 < s.re) :
    logDeriv D.L s = logDeriv D.eulerProduct s := by
  have he : D.L =ᶠ[𝓝 s] D.eulerProduct :=
    (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)).mono
      fun _ ↦ h.L_apply ha
  rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.eq_of_nhds]

lemma hasSum_neg_logDeriv_L (h : D.HasContinuation) (ha : D.HasGrowth a)
    (hs : a + 1 < s.re) : HasSum (D.vonMangoldtTerm s) (-logDeriv D.L s) := by
  rw [h.logDeriv_L ha hs]
  exact ha.hasSum_neg_logDeriv hs

lemma exists_bound_L (h : D.HasContinuation) (ha : D.HasGrowth a)
    {b : ℝ} (hb : a + 1 < b) :
    ∃ C : ℝ, ∀ s : ℂ, b ≤ s.re → ‖D.L s‖ ≤ C ∧
      ‖(D.L s)⁻¹‖ ≤ C ∧ ‖logDeriv D.L s‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha.exists_bound_eulerProduct hb
  refine ⟨C, fun s hs ↦ ?_⟩
  rw [h.L_apply ha (hb.trans_le hs), h.logDeriv_L ha (hb.trans_le hs)]
  exact hC s hs

lemma ord_completed_tempered (h : D.HasContinuation) (ht : D.Tempered)
    (hs : 1 < s.re) : D.completed.ord s = 0 := by
  rw [ht.ord_completed (by linarith)]
  exact h.ord_L ht.growth (by simpa)

lemma completed_support_tempered (h : D.HasContinuation) (ht : D.Tempered)
    {ε : ℂˣ} (hfe : D.HasFE ε) (hs : D.completed.ord s ≠ 0) :
    s.re ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_of_not_gt fun hn ↦ hs ?_, le_of_not_gt fun hn ↦ hs (h.ord_completed_tempered ht hn)⟩
  rw [hfe.ord]
  exact h.ord_completed_tempered ht (by simp; linarith)

lemma eventually_completed_ne_zero (h : D.HasContinuation) :
    ∀ᶠ z in comap Complex.re atTop, D.completed z ≠ 0 := by
  filter_upwards [D.eventually_archFactor_ne_zero, h.eventually_L_ne_zero] with z h₁ h₂
  rw [D.completed_apply_left h₁]
  exact mul_ne_zero (mul_ne_zero (D.conductorFactor_ne_zero z) h₁) h₂

lemma exists_strip (h : D.HasContinuation) {ε : ℂˣ} (hfe : D.HasFE ε) :
    ∃ b : ℝ, ∀ z, D.completed.ord z ≠ 0 → z.re ∈ Set.Icc (1-b) b := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_comap.mp h.eventually_completed_ne_zero)
  have hb' : ∀ z : ℂ, b < z.re → D.completed.ord z = 0 :=
    fun z hz ↦ (MerUnits.ord_eq_zero_iff ..).mpr (hb _ hz.le z rfl)
  refine ⟨b, fun z hz ↦ ⟨le_of_not_gt fun hn ↦ hz ?_,
    le_of_not_gt fun hn ↦ hz (hb' z hn)⟩⟩
  rw [hfe.ord]
  exact hb' _ (by simpa using (lt_sub_comm.mp hn))

end HasContinuation

lemma continues_one : (1 : EulerData K).Continues 1 :=
  ⟨⟨0, hasGrowth_one⟩, .of_forall fun _ ↦ by simp [eulerProduct]⟩

lemma hasContinuation_one : (1 : EulerData K).HasContinuation :=
  continues_one.hasContinuation

@[simp] lemma L_one : (1 : EulerData K).L = 1 := continues_one.L_eq

@[simp] lemma completed_one : (1 : EulerData K).completed = 1 := by simp [completed]

lemma hasFE_one : (1 : EulerData K).HasFE 1 := by simp [hasFE_iff]

lemma Continues.congr_roots (h : D.Continues f) (hr : D.roots = E.roots) : E.Continues f := by
  obtain ⟨a, ha⟩ := h.exists_growth
  refine ⟨⟨a, ha.congr_roots hr⟩, ?_⟩
  have he : D.eulerProduct = E.eulerProduct := by funext s; simp [eulerProduct, localFinite, hr]
  rw [← he]; exact h.eventuallyEq

lemma HasContinuation.congr_roots (h : D.HasContinuation) (hr : D.roots = E.roots) :
    E.HasContinuation :=
  (h.continues.congr_roots hr).hasContinuation

lemma HasContinuation.L_eq_of_roots (h : D.HasContinuation) (hr : D.roots = E.roots) :
    D.L = E.L :=
  (h.continues.congr_roots hr).L_eq.symm

lemma HasContinuation.completed_eq (h : D.HasContinuation) (hr : D.roots = E.roots)
    (ha : D.shifts = E.shifts) (hc : D.conductor = E.conductor) :
    D.completed = E.completed := by
  simp only [completed, h.L_eq_of_roots hr, archFactor, conductorFactor, ha, hc]

section Mul

lemma eulerProduct_mul (hd : D.HasGrowth a) (he : E.HasGrowth a) (hs : a + 1 < s.re) :
    (D * E).eulerProduct s = D.eulerProduct s * E.eulerProduct s := by
  apply ((hd.mul he).hasProd hs).unique
  refine ((hd.hasProd hs).mul (he.hasProd hs)).congr_fun fun v ↦ ?_
  rw [localFinite_mul, MerUnits.mul_apply_left (hd.localFinite_ne_zero v (by linarith))]

lemma Continues.mul (h : D.Continues f) (h' : E.Continues g) :
    (D * E).Continues (f * g) := by
  obtain ⟨a, ha⟩ := h.exists_growth
  obtain ⟨b, hb⟩ := h'.exists_growth
  have hd := ha.mono (le_max_left a b)
  have he := hb.mono (le_max_right a b)
  refine ⟨⟨_, hd.mul he⟩, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (max a b + 1))] with s hs
  have hf : f s ≠ 0 := by rw [h.apply hd hs]; exact hd.eulerProduct_ne_zero hs
  rw [MerUnits.mul_apply_left hf, h.apply hd hs, h'.apply he hs, eulerProduct_mul hd he hs]

lemma HasContinuation.mul (h : D.HasContinuation) (h' : E.HasContinuation) :
    (D * E).HasContinuation :=
  (h.continues.mul h'.continues).hasContinuation

lemma HasContinuation.L_mul (h : D.HasContinuation) (h' : E.HasContinuation) :
    (D * E).L = D.L * E.L :=
  (h.continues.mul h'.continues).L_eq

lemma HasContinuation.completed_mul (h : D.HasContinuation) (h' : E.HasContinuation) :
    (D * E).completed = D.completed * E.completed := by
  simp only [completed, conductorFactor_mul, archFactor_mul, h.L_mul h']
  ac_rfl

lemma HasContinuation.completedCentered_mul (h : D.HasContinuation) (h' : E.HasContinuation) :
    (D * E).completedCentered = D.completedCentered * E.completedCentered := by
  simp only [completedCentered, conductorFactor_mul, map_mul, archFactor_mul, h.L_mul h']
  ac_rfl

lemma HasFE.mul {ε δ : ℂˣ} (hd : D.HasFE ε) (he : E.HasFE δ)
    (h : D.HasContinuation) (h' : E.HasContinuation) :
    (D * E).HasFE (ε * δ) := by
  rw [hasFE_iff, h.completed_mul h', map_mul, map_mul, map_mul, mul_mul_mul_comm
    (MerUnits.const ε), ← hd.eq_mer, ← he.eq_mer]

lemma HasGrowth.left (h : (D * E).HasGrowth a) : D.HasGrowth a := by
  obtain ⟨n, hn⟩ := h.card_bdd
  refine ⟨⟨n, fun v ↦ le_trans ?_ (hn v)⟩, fun v α hα ↦ h.norm_le v α (by simp [hα])⟩
  simp

lemma HasGrowth.right (h : (D * E).HasGrowth a) : E.HasGrowth a := by
  rw [mul_comm] at h; exact h.left

lemma Continues.of_mul (h : (D * E).Continues f) (h' : E.Continues g) :
    D.Continues (f / g) := by
  obtain ⟨a, ha⟩ := h.exists_growth
  refine ⟨⟨a, ha.left⟩, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (a + 1))] with s hs
  have he := ha.right.eulerProduct_ne_zero hs
  have hg : g s ≠ 0 := by rwa [h'.apply ha.right hs]
  rw [MerUnits.div_apply _ hg, h.apply ha hs, h'.apply ha.right hs,
    eulerProduct_mul ha.left ha.right hs, mul_div_cancel_right₀ _ he]

lemma HasContinuation.of_mul (h : (D * E).HasContinuation) (h' : E.HasContinuation) :
    D.HasContinuation :=
  (h.continues.of_mul h'.continues).hasContinuation

lemma HasFE.of_mul {ε δ : ℂˣ} (hd : (D * E).HasFE ε) (he : E.HasFE δ)
    (h : (D * E).HasContinuation) (h' : E.HasContinuation) :
    D.HasFE (ε / δ) := by
  have hm : D.completed = (D * E).completed / E.completed := by
    rw [(h.of_mul h').completed_mul h', mul_div_cancel_right]
  rw [hasFE_iff, hm, map_div, map_div, map_div, div_mul_div_comm, ← hd.eq_mer, ← he.eq_mer]

end Mul

section Prod

variable {ι : Type*} {u : Finset ι} {d : ι → EulerData K}

lemma Continues.prod {F : ι → MerUnits} (h : ∀ i ∈ u, (d i).Continues (F i)) :
    (∏ i ∈ u, d i).Continues (∏ i ∈ u, F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (continues_one (K := K))
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma HasContinuation.prod (h : ∀ i ∈ u, (d i).HasContinuation) :
    (∏ i ∈ u, d i).HasContinuation :=
  (Continues.prod fun i hi ↦ (h i hi).continues).hasContinuation

lemma L_prod (h : ∀ i ∈ u, (d i).HasContinuation) :
    (∏ i ∈ u, d i).L = ∏ i ∈ u, (d i).L :=
  (Continues.prod fun i hi ↦ (h i hi).continues).L_eq

lemma completed_prod (h : ∀ i ∈ u, (d i).HasContinuation) :
    (∏ i ∈ u, d i).completed = ∏ i ∈ u, (d i).completed := by
  simp [completed, conductorFactor_prod, archFactor_prod, L_prod h, Finset.prod_mul_distrib]

lemma completedCentered_prod (h : ∀ i ∈ u, (d i).HasContinuation) :
    (∏ i ∈ u, d i).completedCentered = ∏ i ∈ u, (d i).completedCentered := by
  simp [completedCentered, conductorFactor_prod, archFactor_prod, L_prod h,
    Finset.prod_mul_distrib]

lemma HasFE.prod {ε : ι → ℂˣ} (h : ∀ i ∈ u, (d i).HasContinuation)
    (hfe : ∀ i ∈ u, (d i).HasFE (ε i)) :
    (∏ i ∈ u, d i).HasFE (∏ i ∈ u, ε i) := by
  rw [hasFE_iff, completed_prod h, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi ↦ (hfe i hi).eq_mer

end Prod

section Bar

lemma eulerProduct_bar (D : EulerData K) (s : ℂ) :
    D.bar.eulerProduct s = conj (D.eulerProduct (conj s)) := by
  simp [eulerProduct, localFinite_bar]
  symm
  apply Topology.IsClosedEmbedding.map_tprod
  exact Complex.conjCLE.toHomeomorph.isClosedEmbedding

lemma Continues.bar (h : D.Continues f) :
    D.bar.Continues f.conjugate := by
  obtain ⟨a, ha⟩ := h.exists_growth
  refine ⟨⟨a, ha.bar⟩, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (a + 1))] with s hs
  rw [MerUnits.conjugate_apply, eulerProduct_bar, h.apply ha (s := conj s) hs]

lemma HasContinuation.bar (h : D.HasContinuation) : D.bar.HasContinuation :=
  h.continues.bar.hasContinuation

lemma HasContinuation.L_bar (h : D.HasContinuation) : D.bar.L = D.L.conjugate :=
  h.continues.bar.L_eq

lemma HasContinuation.completed_bar (h : D.HasContinuation) :
    D.bar.completed = D.completed.conjugate := by
  simp [completed, archFactor_bar, h.L_bar]

lemma HasContinuation.completedCentered_bar (h : D.HasContinuation) :
    D.bar.completedCentered = D.completedCentered.conjugate := by
  simp [completedCentered, archFactor_bar, h.L_bar, MerUnits.conjugate_translate, map_ofNat]

lemma HasFE.bar {ε : ℂˣ} (hfe : D.HasFE ε) (h : D.HasContinuation) :
    D.bar.HasFE (star ε) := by
  apply hasFE_of_eqn
  intro z
  simpa [h.completed_bar] using congrArg conj (hfe.eqn (conj z))

end Bar

section Translate
variable (w : ℂ)

lemma eulerProduct_translate (D : EulerData K) (s : ℂ) :
    (D.translate w).eulerProduct s = D.eulerProduct (s + w) := by
  simp [eulerProduct, localFinite_translate]

lemma Continues.translate (h : D.Continues f) :
    (D.translate w).Continues (f.translate w) := by
  obtain ⟨a, ha⟩ := h.exists_growth
  refine ⟨⟨_, ha.translate w⟩, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (a + 1 - w.re))] with s hs
  rw [MerUnits.translate_apply, eulerProduct_translate, h.apply ha (sub_lt_iff_lt_add.mp hs)]

lemma HasContinuation.translate (h : D.HasContinuation) :
    (D.translate w).HasContinuation :=
  (h.continues.translate w).hasContinuation

lemma HasContinuation.L_translate (h : D.HasContinuation) :
    (D.translate w).L = D.L.translate w :=
  (h.continues.translate w).L_eq

lemma HasContinuation.completed_translate (h : D.HasContinuation) :
    (D.translate w).completed =
      MerUnits.const (D.conductorUnit w)⁻¹ * D.completed.translate w := by
  simp only [completed, conductorFactor_translate, archFactor_translate, h.L_translate,
    map_mul, translate_conductorFactor, map_inv, mul_assoc, inv_mul_cancel_left]

lemma HasContinuation.ord_completed_translate (h : D.HasContinuation) (z : ℂ) :
    (D.translate w).completed.ord z = D.completed.ord (z + w) := by
  rw [h.completed_translate, MerUnits.ord_mul, MerUnits.ord_const, MerUnits.ord_translate,
    zero_add]

lemma HasContinuation.completedCentered_translate (h : D.HasContinuation) :
    (D.translate w).completedCentered =
      MerUnits.const (D.conductorUnit w)⁻¹ * D.completedCentered.translate w := by
  rw [completedCentered_eq, D.completedCentered_eq, map_mul, MerUnits.translate_const,
    h.completed_translate, mul_left_comm]
  rfl

lemma HasFE.translate {ε : ℂˣ} (hfe : D.HasFE ε) (h : D.HasContinuation)
    (hw : w.re = 0) :
    (D.translate w).HasFE
      ((D.conductorUnit w)⁻¹ * ε * star (D.conductorUnit w)) := by
  have hw' : conj w = -w := by apply Complex.ext <;> simp [hw]
  apply hasFE_of_eqn
  intro z
  rw [h.completed_translate, MerUnits.const_mul_apply, MerUnits.const_mul_apply,
    MerUnits.translate_apply, MerUnits.translate_apply, hfe.eqn (z + w), map_add, hw',
    ← sub_sub, sub_neg_eq_add]
  generalize D.conductorUnit w = c
  simp [mul_assoc]

end Translate

section Omit
open Classical

variable (S : Finset (FinPlace K))

lemma exists_growth_finite (h : ∀ v ∉ S, D.roots v = 0) :
    ∃ a, D.HasGrowth a := by
  have hc : ∃ n, ∀ v, (D.roots v).card ≤ n := by
    refine ⟨S.sup (fun v ↦ (D.roots v).card), fun v ↦ ?_⟩
    by_cases hv : v ∈ S
    · exact Finset.le_sup (f := fun v ↦ (D.roots v).card) hv
    · simp [h v hv]
  suffices he : ∀ᶠ a in atTop, D.HasGrowth a from he.exists
  have he : ∀ᶠ a : ℝ in atTop, ∀ v ∈ S, ∀ α ∈ D.roots v, ‖α‖ ≤ (v.q : ℝ) ^ a := by
    refine (eventually_all_finite S.finite_toSet).mpr fun v _ ↦ ?_
    have hf : Set.Finite {α | α ∈ D.roots v} := by simp
    refine (eventually_all_finite hf).mpr fun α _ ↦ ?_
    exact (tendsto_rpow_atTop_of_base_gt_one (v.q : ℝ) (by exact_mod_cast v.one_lt_q)).eventually
      (eventually_ge_atTop _)
  filter_upwards [he] with a ha
  refine ⟨hc, fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · exact ha v hv
  · simp [h v hv]

lemma continues_finite (h : ∀ v ∉ S, D.roots v = 0) :
    D.Continues (∏ v ∈ S, D.localFinite v) := by
  obtain ⟨a, ha⟩ := exists_growth_finite S h
  refine ⟨⟨a, ha⟩, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop a)] with s hs
  rw [MerUnits.prod_apply (fun v _ ↦ (ha.ord_localFinite v hs).ge)]
  symm
  exact (hasProd_prod_of_ne_finset_one (fun v hv ↦ by simp [localFinite, h v hv])).tprod_eq

private lemma exists_omitted_data (D : EulerData K) :
    ∃ E, D.omit S * E = D ∧ E.Continues (∏ v ∈ S, D.localFinite v) := by
  let E : EulerData K :=
    ⟨fun v ↦ if v ∈ S then D.roots v else 0, fun _ ↦ 0, 1, zero_lt_one⟩
  refine ⟨E, ?_, ?_⟩
  · ext v
    · by_cases hv : v ∈ S <;> simp [roots_omit, E, hv]
    · simp [E]
    · simp [E]
  · rw [show (∏ v ∈ S, D.localFinite v) = ∏ v ∈ S, E.localFinite v from
      Finset.prod_congr rfl fun v hv ↦ by simp [localFinite, E, hv]]
    exact continues_finite S fun v hv ↦ by simp [E, hv]

lemma Continues.omit (h : D.Continues f) :
    (D.omit S).Continues (f / ∏ v ∈ S, D.localFinite v) := by
  obtain ⟨E, he, he'⟩ := exists_omitted_data S D
  exact Continues.of_mul (by rwa [he]) he'

lemma HasContinuation.omit (h : D.HasContinuation) :
    (D.omit S).HasContinuation :=
  (h.continues.omit S).hasContinuation

lemma HasContinuation.of_omit (h : (D.omit S).HasContinuation) : D.HasContinuation := by
  obtain ⟨E, he, he'⟩ := exists_omitted_data S D
  rw [← he]
  exact h.mul he'.hasContinuation

lemma HasContinuation.L_omit (h : D.HasContinuation) :
    (D.omit S).L = D.L / ∏ v ∈ S, D.localFinite v :=
  (h.continues.omit S).L_eq

lemma HasContinuation.completed_omit (h : D.HasContinuation) :
    (D.omit S).completed = D.completed / ∏ v ∈ S, D.localFinite v := by
  simp [completed, h.L_omit, mul_div_assoc]

lemma HasContinuation.ord_L_le_omit (h : D.HasContinuation) (s : ℂ) :
    D.L.ord s ≤ (D.omit S).L.ord s := by
  rw [h.L_omit, MerUnits.ord_div, MerUnits.ord_prod]
  rw [le_sub_iff_add_le]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun v _ ↦ D.ord_localFinite_nonpos s v)

lemma HasContinuation.ord_L_omit (h : D.HasContinuation) (ha : D.HasGrowth a)
    (hs : a < s.re) : (D.omit S).L.ord s = D.L.ord s := by
  simp [h.L_omit, ha.ord_localFinite _ hs]

end Omit
end EulerData
end OAI.NumberTheory.Langlands
