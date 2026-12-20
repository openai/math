module

public import OAI.NumberTheory.RankCircuits.Bose.Profile

/-!
# Representing measure
Using polar compactification and Riesz-Markov.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose.Heat
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace NNReal CompactlySupported

private abbrev Zone (E : Type) [NormedAddCommGroup E] :=
  Metric.sphere (0:E) 1 × ℝ≥0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r : Pair E} {F : Finset (Pair E)}

private def cap (hf : Good r F) : Zone E →C_c ℝ where
  toFun z := excess r F z.1 z.2
  continuous_toFun := excess_continuous (by fun_prop) (by fun_prop)
  hasCompactSupport' := by
    obtain ⟨C,hC,h⟩ := hf.cone
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ≥0)) (b:=(⟨C,hC.le⟩ : ℝ≥0)))) ?_
    intro z hz
    refine ⟨trivial, bot_le, ?_⟩
    by_contra! hn
    exact hz (h _ _ (by simpa using show C ≤ (z.2:ℝ) from (lt_of_not_ge hn).le))


private theorem cap_mono {G} {hf : Good r F} {hg : Good r G} (h : cap hf ≤ cap hg)
    (k : E) (a : ℝ) (ha : 0 ≤ a) :
    excess r F k a ≤ excess r G k a := by
  by_cases hk : k = 0
  · obtain ⟨C,-,hv⟩ := hf.cone
    rw [hk,hv 0 _ (by simpa)]
    exact excess_nonneg ..
  have ht : 0 < ‖k‖⁻¹ := by positivity
  have hu : ‖k‖⁻¹ • k ∈ Metric.sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul, Real.norm_of_nonneg ht.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  apply le_of_mul_le_mul_left _ ht
  rw [← excess_smul _ _ _ _ ht.le, ← excess_smul _ _ _ _ ht.le]
  exact h (⟨_,hu⟩, ⟨_,mul_nonneg ht.le ha⟩)

variable {ι : Type*} {K S : Type} [Field K] (L : Heat ι E K S)

private def graph (r : Pair E) : Set ((Zone E →C_c ℝ) × ℝ) :=
  {y | ∃ (F : Finset (Pair E)), r ∈ F ∧ ∃ h : Good r F, y = (cap h,L.U r F)}

variable [Price.Geometry]


omit [Price.Geometry] in
private theorem graph_zero (r : Pair E) : 0 ∈ L.graph r := by
  refine ⟨insert r ∅,Finset.mem_insert_self ..,by simp [Good],Prod.ext ?_ ?_⟩
  · ext; change 0 = excess _ _ _ _
    simp [excess]
  · exact (L.U_insert _ _ |>.trans (L.U_empty _)).symm

private theorem add_hinge {y} (hy : y ∈ L.graph r) (u : Pair E) (hu : u.score < 0) :
    ∃ x ∈ L.graph r, (∀ z, x.1 z = y.1 z + max 0 (linear u z.1 z.2)) ∧
      x.2 = y.2 + L.rate u := by
  obtain ⟨F,hr,h,rfl⟩ := hy
  have hg := h.union (by simpa using h.sweep hu zero_le_one :
    Good r (F.image (sweep u 1)))
  refine ⟨_,⟨_,Finset.mem_union_left _ hr,hg,rfl⟩,fun z => ?_, L.extrusion hr h hu⟩
  rw [max_comm]
  exact excess_sweep hr u ..

private theorem hinge (r : Pair E) (u : Pair E) (hu : u.score < 0) :
    ∃ x, Extends (L.graph r) x ∧ (∀ z, x.1 z = max 0 (linear u z.1 z.2)) ∧
      x.2 = L.rate u := by
  obtain ⟨x,-,hx,hx'⟩ := L.add_hinge (L.graph_zero r) u hu
  simp only [Prod.fst_zero, Prod.snd_zero, CompactlySupportedContinuousMap.zero_apply,zero_add] at hx hx'

  refine ⟨x,?_,hx,hx'⟩
  intro y hy t ht
  obtain ⟨w,hw,e,e'⟩ := L.add_hinge hy ⟨t • u.site,t*u.score⟩ (mul_neg_of_pos_of_neg ht hu)
  suffices eq : y + t • x = w by rw [eq]; exact hw
  apply Prod.ext
  · ext z
    change y.1 z + t * x.1 z = w.1 z
    rw [hx,e, mul_max_of_nonneg _ _ ht.le,mul_zero]
    simp [linear,real_inner_smul_left,mul_add,mul_assoc]
  · change y.2 + t*x.2 = _
    rw [hx',e']
    simp only [rate,hingeCost,norm_smul, Real.norm_of_nonneg ht.le,
      ← mul_neg, mul_div_assoc]
    rw [← mul_assoc, ← mul_div_assoc t, mul_div_mul_left _ _ ht.ne']

variable [MeasurableSpace E] [BorelSpace E]

private theorem polar (hf : Good r F) :
    ∃ μ : Measure (Zone E), IsLocallyFiniteMeasure μ ∧
      (∫ z, cap hf z ∂μ) = L.U r F ∧
      ∀ u : Pair E, u.score < 0 → ∃ f : Zone E →C_c ℝ,
        (∀ z, f z = max 0 (linear u z.1 z.2)) ∧ (∫ z, f z ∂μ) = L.rate u := by
  have h : (cap hf,L.U r F) ∈ L.graph r := by
    refine ⟨_, Finset.mem_insert_self .., hf.insert, Prod.ext ?_ (L.U_insert ..).symm⟩
    ext; exact (excess_insert ..).symm

  refine (representing (L.graph_zero r) h ?_ ?_).imp ?_
  · rintro _ ⟨G,-,hg,rfl⟩ _ ⟨H,-,hh,rfl⟩ hle
    exact L.U_excess_mono hh hg (cap_mono (hf:=hg) (hg:=hh) hle)
  · intro z
    obtain ⟨x,hx,e,-⟩ := L.hinge r ⟨((z.2 : ℝ)+1) • (z.1:E),-1⟩ (by norm_num)
    refine ⟨_,hx,fun w => (e w).symm ▸ (le_max_left _ _),?_⟩
    rw [e]
    simp [linear, real_inner_smul_left]
  · rintro μ ⟨hm,hg,he⟩
    refine ⟨hm,hg,fun u hu => ?_⟩
    obtain ⟨x,hx,e,e'⟩ := L.hinge r u hu
    exact ⟨_,e,(he x hx).trans e'⟩

omit [Price.Geometry] [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
private theorem rate_tendsto (x : E) :
    Tendsto (fun a => L.rate ⟨x,a⟩) atBot (𝓝 0) := by
  by_cases hx : x = 0
  · simp [rate,hingeCost,hx]
  simp only [rate, hingeCost, neg_div, neg_neg]
  have ht := Real.tendsto_exp_atBot.comp
    ((tendsto_id.atBot_div_const L.pos).atBot_div_const (norm_pos_iff.mpr hx))
  simpa using (((ht.const_sub 1).log (by norm_num)).neg.const_mul ‖x‖)

open TopologicalSpace

omit [Price.Geometry] in
private theorem boundary {μ : Measure (Zone E)} [IsLocallyFiniteMeasure μ]
    (h : ∀ u : Pair E, u.score < 0 → ∃ f : Zone E →C_c ℝ,
        (∀ z, f z = max 0 (linear u z.1 z.2)) ∧ (∫ z, f z ∂μ) = L.rate u) :
    ∀ᵐ z ∂μ, z.2 ≠ 0 := by
  have each (x : E) : ∀ᵐ z ∂μ, z.2 = 0 → ⟪x,(z.1:E)⟫ ≤ 0 := by
    obtain ⟨f,hf,-⟩ := h ⟨x,-1⟩ (by norm_num)
    have hm : MeasurableSet {z : Zone E | z.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
    let g := {z : Zone E | z.2 = 0}.indicator (⇑f)
    have hg : 0 ≤ g := Set.indicator_nonneg fun z _ => (hf z).symm ▸ le_max_left ..
    have hi : Integrable g μ := f.integrable.indicator hm
    have hz : (∫ z, g z ∂μ) = 0 := by
      refine le_antisymm (ge_of_tendsto (L.rate_tendsto x) ?_) (integral_nonneg hg)
      filter_upwards [eventually_lt_atBot 0] with a ha
      obtain ⟨w,hw,e⟩ := h ⟨x,a⟩ ha
      rw [← e]
      apply integral_mono hi w.integrable
      intro z
      by_cases ez : z.2 = 0 <;> simp [g,ez,hf,hw,linear]

    filter_upwards [(integral_eq_zero_iff_of_nonneg hg hi).mp hz] with z ez h0
    simpa [g,h0,hf,linear] using ez.le
  filter_upwards [ae_all_iff.mpr fun n => each (denseSeq E n)] with z hz h0
  have h1 : ∀ x : E, ⟪x,(z.1:E)⟫ ≤ 0 :=
    fun x => (denseRange_denseSeq E).induction_on x
      (isClosed_le (by fun_prop) continuous_const) (fun n => hz n h0)
  exact (not_le.mpr zero_lt_one) (show (1:ℝ) ≤ 0 by simpa using h1 z.1)


lemma represent (hf : Good r F) :
    ∃ ν : Measure E, SFinite ν ∧ (∀ᵐ k ∂ν, k ≠ 0) ∧ Integrable (gain r F) ν ∧
      (∫ k, gain r F k ∂ν) = L.U r F ∧ ∀ x a, 0 < a →
        Integrable (fun k => max 0 (⟪x,k⟫ - a)) ν ∧
        (∫ k, max 0 (⟪x,k⟫ - a) ∂ν) = L.rate ⟨x, -a⟩ := by
  obtain ⟨μ,H,hf',hh⟩ := L.polar hf
  have hb := L.boundary hh
  let coord (z : Zone E) := (z.2 : ℝ)⁻¹ • (z.1:E)
  have hm : Measurable coord := by unfold coord; fun_prop
  let ν := (μ.withDensity fun z => (z.2:ENNReal)).map coord
  have hz : ∀ᵐ k ∂ν, k ≠ 0 := by
    unfold ν
    rw [ae_map_iff (p:=fun k => k ≠ 0) hm.aemeasurable (measurableSet_singleton _).compl,
      ae_withDensity_iff (by fun_prop)]
    filter_upwards [hb] with z hz _
    unfold coord
    refine smul_ne_zero (by simpa) ?_
    rw [← norm_ne_zero_iff]
    simp
  have transfer g (hg : Continuous g) (f : Zone E →C_c ℝ) b
      (hf : (∫ z, f z ∂μ) = b)
      (he : ∀ z, z.2 ≠ 0 → (z.2:ℝ) * g (coord z) = f z) :

      Integrable g ν ∧ (∫ k, g k ∂ν) = b := by
    have hae : (fun z => z.2 • g (coord z)) =ᵐ[μ] ⇑f := hb.mono he
    unfold ν
    rw [integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
      integrable_withDensity_iff_integrable_smul measurable_snd,
      integral_map hm.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul measurable_snd]
    exact ⟨f.integrable.congr hae.symm,(integral_congr_ae hae).trans hf⟩
  have hv := transfer _ (gain_continuous r F) _ _ hf' (fun z h => by
    rw [gain,← excess_smul _ _ _ _ (NNReal.coe_nonneg z.2)]
    unfold coord
    rw [smul_smul,mul_inv_cancel₀ (by simpa), one_smul,mul_one]
    rfl)
  refine ⟨ν,inferInstance,hz,hv.1,hv.2,fun x a ha => ?_⟩
  obtain ⟨f,hf,hf'⟩ := hh ⟨x,-a⟩ (neg_neg_of_pos ha)
  refine transfer _ (by fun_prop) _ _ hf' (fun z h => ?_)
  rw [hf,mul_max_of_nonneg _ _ (NNReal.coe_nonneg z.2),mul_zero,mul_sub]
  unfold coord
  rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (by simpa),one_mul]
  simp [linear,mul_comm,sub_eq_add_neg]
