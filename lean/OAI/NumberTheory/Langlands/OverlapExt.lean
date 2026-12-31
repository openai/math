module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.Riesz
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Contact measure is determined by the overlap law. Also projection
and covariance variants. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set TimeGroup Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]

namespace Profile

private def stripK (K : Set (TimeGroup G)) (hk : IsCompact K) : Profile G :=
  strip hk.measurableSet (hk.isClosed.closure_eq.symm ▸ hk) 1

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
private lemma tsupport_stripK (K : Set (TimeGroup G)) (hk : IsCompact K) :
    tsupport (stripK K hk) ⊆ K :=
  closure_minimal (support_indicator_subset ..) hk.isClosed

private lemma normalized (K : Set (TimeGroup G)) (hk : IsCompact K) (ho : 1 ∈ interior K) :
    ∃ A : Profile G, tsupport A ⊆ K ∧ A.moment = 1 := by
  have hp : 0 < (kappa G).real K :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos _ ⟨_,ho⟩).trans_le
      (measure_mono interior_subset)).ne' hk.measure_lt_top.ne
  let c : ℝ≥0 := ⟨((kappa G).real K)⁻¹, (inv_pos.mpr hp).le⟩
  refine ⟨c • (stripK K hk).weight (-1), ?_, ?_⟩
  · refine closure_minimal (fun x hx => ?_) hk.isClosed
    by_contra h
    exact hx (by simp [stripK, h])
  · simp [moment_eq_mass_weight, stripK, mass_strip]
    exact inv_mul_cancel₀ hp.ne'

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] in
private lemma tube {K U : Set (TimeGroup G)} (hk : IsCompact K) (hu : IsOpen U)
    (h : K ⊆ U) :
    ∃ V : Set (TimeGroup G), IsCompact V ∧ 1 ∈ interior V ∧ V⁻¹ * (V * K) ⊆ U := by
  let e := (1 : TimeGroup G)
  have ho : IsOpen ({p : (TimeGroup G × TimeGroup G) × TimeGroup G |
      p.1.1⁻¹ * (p.1.2 * p.2) ∈ U}) :=
    hu.preimage ((continuous_fst.comp continuous_fst).inv.mul
      ((continuous_snd.comp continuous_fst).mul continuous_snd))
  obtain ⟨W,_,hw,_,hew,hku,hall⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (e,e))) hk ho (by
      rintro ⟨_,x⟩ ⟨rfl : _ = _,hx⟩
      simpa [e] using h hx)
  obtain ⟨V, P, hv,hp,hev,hep,hsub⟩ := isOpen_prod_iff.mp hw e e (hew rfl)
  obtain ⟨D, hD, hi, hd⟩ := exists_compact_subset (hv.inter hp) ⟨hev, hep⟩
  refine ⟨D,hD,hi,?_⟩
  rintro _ ⟨a,ha,_,⟨b,hb,x,hx,rfl⟩,rfl⟩
  rw [← inv_inv a]
  exact hall (a := ((a⁻¹,b),x)) ⟨hsub ⟨(hd ha).1,(hd hb).2⟩, hku hx⟩

private lemma bump {K U : Set (TimeGroup G)} (hk : IsCompact K) (hu : IsOpen U)
    (hne : 1 ∉ U) (h : K ⊆ U) :
    ∃ (A B : Profile G), Disjoint (tsupport A) (tsupport B) ∧
      (∀ z, A.interaction B z ∈ Icc 0 1) ∧
      (∀ z ∈ K, A.interaction B z = 1) ∧ tsupport (A.interaction B) ⊆ U := by
  obtain ⟨V,hv,hi,hsub⟩ := tube hk hu h
  obtain ⟨A, ha, hnorm⟩ := normalized V hv hi
  let B := stripK (V * K) (hv.mul hk)
  have hb : tsupport B ⊆ V * K := tsupport_stripK ..
  have ht : (tsupport A)⁻¹ * tsupport B ⊆ U :=
    (mul_subset_mul (Set.inv_subset_inv.mpr ha) hb).trans hsub
  refine ⟨A,B, ?_, fun z => ⟨interaction_nonneg .., ?_⟩, ?_, (tsupport_interaction ..).trans ht⟩
  · exact disjoint_left.mpr fun x hx h' =>
      hne (ht ⟨x⁻¹, inv_mem_inv.mpr hx, x, h', inv_mul_cancel x⟩)
  · rw [← hnorm, moment_eq_mass_weight, mass]
    refine integral_mono (integrable_interaction_row ..) (integrable _) (fun a => ?_)
    have : B (a*z) ≤ 1 := by simp [B, stripK, indicator]; split <;> simp
    rw [weight_apply, one_mul, mul_comm _ (A _)]
    exact mul_le_of_le_one_right (mul_nonneg (A.nonneg _) (scale_pos _).le) this
  · intro z hz
    rw [← hnorm, interaction, moment]
    congr 1
    ext a
    by_cases hx : a ∈ V
    · have : a * z ∈ V*K := mul_mem_mul hx hz
      simp [B, stripK, this, scale, mul_comm (A _)]
    · simp [image_eq_zero_of_notMem_tsupport (mt (@ha a) hx)]

omit [T2Space G] in
lemma crossing_pull {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [CompactSpace H] [SecondCountableTopology H] (φ : H →ₜ* G) (hφ : Function.Surjective φ)
    (A B : Profile G) :
    (A.pull φ).crossing (B.pull φ) = (A.crossing B).pull φ := by
  ext z
  rw [crossing_apply, pull_apply, crossing_apply, interaction, interaction]
  rw [← (kappa_preserving φ hφ).map_eq]
  rw [integral_map (kappa_preserving φ hφ).measurable.aemeasurable
    (by rw [(kappa_preserving φ hφ).map_eq]; exact (integrable_interaction_row ..).aestronglyMeasurable)]
  congr 1
  ext a
  rw [pull_apply, pull_apply, map_mul]
  rfl

end Profile

lemma FiniteOffOne.ext_crossing {μ ν : Measure (TimeGroup G)}
    (hf : FiniteOffOne μ) (hzero : ν {1} = 0)
    (h : ∀ A B : Profile G, Disjoint (tsupport A) (tsupport B) →
      (A.crossing B).fee μ = (A.crossing B).fee ν) :
    μ = ν := by
  let P := fun f => ∃ A B : Profile G,
    Disjoint (tsupport A) (tsupport B) ∧ A.interaction B = f
  have ht : TestsOffOne P := {
    continuous := by rintro _ ⟨A,B,hd,rfl⟩; exact A.continuous_interaction B
    compact := by rintro _ ⟨A,B,hd,rfl⟩; exact A.hasCompactSupport_interaction B
    away := by rintro _ ⟨A,B,hd,rfl⟩; exact A.one_notMem_tsupport_interaction B hd
    bump := by
      intro K U hk hu hn hku
      obtain ⟨A,B,hd,ht⟩ := Profile.bump hk hu hn hku
      exact ⟨_,⟨A,B,hd,rfl⟩,ht⟩
  }
  have hg : FiniteOffOne ν := by
    refine ⟨hzero, ?_⟩
    intro K hk hn
    obtain ⟨A,B,hd,_,he,_⟩ := Profile.bump hk isOpen_compl_singleton (by simp)
      (subset_compl_singleton_iff.mpr hn)
    have hle : ν K ≤ (A.crossing B).fee ν := by
      rw [← lintegral_indicator_one hk.measurableSet]
      refine lintegral_mono (fun z => ?_)
      by_cases hz : z ∈ K
      · simp [hz, Profile.crossing_apply, he z hz]
      · simp [hz]
    apply hle.trans_lt
    rw [← h A B hd, ← Profile.integrable_iff_fee]
    exact hf.integrable (A.continuous_crossing B) (A.crossing B).hasCompactSupport
      (A.one_notMem_tsupport_interaction B hd)
  apply hf.ext_of_integral hg ht
  rintro _ ⟨A,B,hd,rfl⟩
  have hh (m : Measure _) : ∫ z, A.interaction B z ∂m = ((A.crossing B).fee m).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall (A.interaction_nonneg B))
      (A.continuous_interaction B).aestronglyMeasurable
  rw [hh, hh, h A B hd]

omit [SecondCountableTopology G] [T2Space G] [IsTopologicalGroup G] [CompactSpace G] in
lemma Profile.fee_pull {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
    (φ : H →ₜ* G) (μ : Measure (TimeGroup H)) {A : Profile G} (h : A 1 = 0) :
    (A.pull φ).fee μ = A.fee (mapOffOne (map φ) μ) := by
  rw [mapOffOne_eq_restrict_map (map_continuous (map φ)).measurable.aemeasurable,
    fee, fee, setLIntegral_eq_of_support_subset, lintegral_map A.measurable.ennreal_ofReal
    (map_continuous (map φ)).measurable]
  · rfl
  · exact subset_compl_singleton_iff.mpr (by simp [h])

namespace FundamentalCurve.Contact.OverlapLaw

variable {μ ν : Measure (TimeGroup G)} {m : ℝ} {O : ℝ → ℝ → Profile G → Profile G → ℝ}

lemma unique (h : OverlapLaw μ m O) (h' : OverlapLaw ν m O)
    (hf : FiniteOffOne μ) (hf' : ν {1} = 0) (hm : 0 < m) :
    μ = ν := by
  apply hf.ext_crossing hf'
  intro A B hd
  have hd' : Disjoint (Function.support A) (Function.support B) := hd.mono subset_closure subset_closure
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
  rw [← h.length hd' le_rfl, h'.length hd' le_rfl]

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [CompactSpace H] [SecondCountableTopology H]
  {OH : ℝ → ℝ → Profile H → Profile H → ℝ} {μH : Measure (TimeGroup H)}

/-- Reading the overlap at a quotient level. -/
lemma map (φ : H →ₜ* G) (hφ : Function.Surjective φ) (h : OverlapLaw μH m OH)
    (ht : ∀ w t, 0 ≤ w → 0 ≤ t → ∀ A B, OH w t (A.pull φ) (B.pull φ) = O w t A B) :
    OverlapLaw (mapOffOne (TimeGroup.map φ) μH) m O := by
  have strip (X : Profile G) :
      ∃ Y : Profile H,
        Y.fee μH = X.fee (mapOffOne (TimeGroup.map φ) μH) ∧
        (∀ z, TimeGroup.map φ z ≠ 1 → Y z = X (TimeGroup.map φ z)) ∧
        Y ≤ X.pull φ := by
    let V := X.restrict (measurableSet_singleton 1).compl
    have hV : V 1 = 0 := by simp [V]
    have he z (hz : z ≠ 1) : V z = X z := by simp [V,hz]
    refine ⟨V.pull φ, ?_, fun z hz => he _ hz, ?_⟩
    · rw [Profile.fee_pull _ _ hV, Profile.fee, Profile.fee]
      apply lintegral_congr_ae
      have : ∀ᵐ z ∂mapOffOne (TimeGroup.map φ) μH, z ≠ 1 := by simp [ae_iff]
      exact this.mono (fun z hz => congrArg ENNReal.ofReal (he z hz))
    · suffices V ≤ X from fun _ => this _
      intro z
      by_cases hz : z = 1
      · rw [hz,hV]; exact X.nonneg _
      · exact (he z hz).le
  have dis {A B : Profile G} (hd : Disjoint (Function.support A) (Function.support B)) :
      Disjoint (Function.support (A.pull φ)) (Function.support (B.pull φ)) :=
    disjoint_left.mpr fun x hx hy => disjoint_left.mp hd (show TimeGroup.map φ x ∈ _ from hx) hy
  have charge {A B : Profile G} (hd : Disjoint (Function.support A) (Function.support B)) :
      ((A.pull φ).crossing (B.pull φ)).fee μH =
        (A.crossing B).fee (mapOffOne (TimeGroup.map φ) μH) := by
    rw [Profile.crossing_pull φ hφ, Profile.fee_pull]
    refine A.interaction_eq_zero _ (.of_forall fun a => ?_)
    rw [mul_one]
    by_contra! hn
    exact disjoint_left.mp hd hn.1 hn.2
  constructor
  · intro A U E her w t hA hE ht0 ht'
    obtain ⟨Y,hfee,-,hle⟩ := strip U
    have her' : Erodes (A.pull φ) Y (E.pull φ) := by
      intro a z ha hz
      calc
        _ ≤ (A.pull φ) a + (U.pull φ) z / scale a := by
          gcongr; exacts [(scale_pos _).le, hle z]
        _ ≤ _ := by
          rw [Profile.pull_apply E, map_mul]
          exact her _ _ ha (hz.trans_le (hle z))
    rw [← ht _ _ (A.mass_nonneg.trans hA) ht0, h.erode her' _ _ ht0 (ht'.trans hfee.ge),
        Profile.mass_pull A _ hφ]
    · rwa [Profile.mass_pull _ _ hφ]
    · rwa [Profile.mass_pull _ _ hφ]
  · intro A B hd w hw
    have hw0 := (add_nonneg A.mass_nonneg B.mass_nonneg).trans hw
    rw [← charge hd, ← h.length (dis hd) (w := w)]
    · exact iSup_congr fun t => iSup_congr fun ht0 => by rw [ht w t hw0 ht0]
    · simpa [Profile.mass_pull _ _ hφ]
  · intro A B hd X hcap w t hw ht0 ht'
    obtain ⟨Y,hfee,he,_⟩ := strip X
    have hw0 := (add_nonneg A.mass_nonneg B.mass_nonneg).trans hw
    have cap : Caps (A.pull φ) (B.pull φ) Y := by
      intro a z ha hb
      rw [Profile.pull_apply, map_mul] at hb
      have hne : TimeGroup.map φ z ≠ 1 := by
        intro he
        rw [he,mul_one] at hb
        exact disjoint_left.mp hd ha.ne' hb.ne'
      rw [he z hne, Profile.pull_apply B, map_mul]
      exact hcap _ _ ha hb
    rw [← ht _ _ hw0 ht0, ← charge hd]
    exact h.at_cap (dis hd) cap (by simpa [Profile.mass_pull _ _ hφ]) ht0 (hfee.le.trans ht')

lemma inversion (h : OverlapLaw μ m O) (hf : FiniteOffOne μ) (hm : 0 < m)
    (hs : ∀ w t, 0 ≤ w → 0 ≤ t → ∀ A B, O w t A B = O w t B A) :
    μ.map (·⁻¹) = μ.withDensity (fun z => ENNReal.ofReal ((scale z)⁻¹)) := by
  let f z := ENNReal.ofReal ((scale (G := G) z)⁻¹)
  have mf : Measurable f := continuous_scale.measurable.inv.ennreal_ofReal
  suffices h : μ = (μ.withDensity f).map Inv.inv by
    conv_lhs => rw [h]
    rw [Measure.map_map measurable_inv measurable_inv,
        show (Inv.inv ∘ Inv.inv : TimeGroup G → _) = id from funext inv_inv, Measure.map_id]
  apply hf.ext_crossing
  · have : Inv.inv ⁻¹' ({1} : Set (TimeGroup G)) = {1} := by ext; simp
    rw [Measure.map_apply measurable_inv (measurableSet_singleton _), this]
    exact withDensity_absolutelyContinuous _ _ hf.zero
  intro A B hd
  have hd' : Disjoint (Function.support A) (Function.support B) := hd.mono subset_closure subset_closure
  have hfee : (A.crossing B).fee μ = (B.crossing A).fee μ := by
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
    rw [← h.length hd' le_rfl, ← h.length hd'.symm (add_comm ..).le]
    exact iSup_congr fun t => iSup_congr fun ht => congrArg _ (hs _ _ (add_nonneg
      A.mass_nonneg B.mass_nonneg) ht A B)
  rw [hfee, Profile.fee, Profile.fee, lintegral_map (A.crossing B).measurable.ennreal_ofReal measurable_inv,
    lintegral_withDensity_eq_lintegral_mul _ mf
      (by exact ((A.crossing B).measurable.comp measurable_inv).ennreal_ofReal)]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, f, Profile.crossing_apply, Profile.interaction_inv]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (scale_pos _).le), inv_mul_cancel_left₀ (scale_pos _).ne']

lemma covariance {O' : ℝ → ℝ → Profile G → Profile G → ℝ} (z : TimeGroup G)
    (h : OverlapLaw μ m O) (h' : OverlapLaw ν m O')
    (hf : FiniteOffOne μ) (hzero : ν {1} = 0) (hm : 0 < m)
    (he : ∀ w t, 0 ≤ w → 0 ≤ t → ∀ A B,
      scale z * O w t A B = O' w (scale z * t) (A.right z) (B.right z)) :
    μ = ν.map (fun u => z * u * z⁻¹) := by
  let j := fun u => z * u * z⁻¹
  have mj : Measurable j := by unfold j; fun_prop
  apply hf.ext_crossing
  · have : j ⁻¹' {1} = {1} := by ext; simp [j,mul_inv_eq_one]
    change ν.map j {1} = 0
    rw [Measure.map_apply mj (measurableSet_singleton _), this, hzero]
  intro A B hd
  have hd' : Disjoint (Function.support A) (Function.support B) := hd.mono subset_closure subset_closure
  have hd'' : Disjoint (Function.support (A.right z)) (Function.support (B.right z)) :=
    disjoint_left.mpr fun x hx hy => disjoint_left.mp hd' (show x*z⁻¹ ∈ _ from hx) hy
  obtain hz := scale_pos z
  have hw := add_nonneg A.mass_nonneg B.mass_nonneg
  have hfee : ENNReal.ofReal (scale z) * (A.crossing B).fee μ =
      ((A.right z).crossing (B.right z)).fee ν := by
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
    rw [mul_left_comm, ← h.length hd' le_rfl,
      ← h'.length hd'' (w := A.mass+B.mass) (by simp)]
    simp only [ENNReal.mul_iSup, ← ENNReal.ofReal_mul hz.le]
    apply le_antisymm
    · exact iSup_le fun t => iSup_le fun ht => le_iSup₂_of_le _ (mul_nonneg hz.le ht) (by rw [he _ _ hw ht])
    · refine iSup_le fun t => iSup_le fun ht => le_iSup₂_of_le _ (div_nonneg ht hz.le) ?_
      rw [he _ _ hw (div_nonneg ht hz.le), mul_div_cancel₀ _ hz.ne']
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top).mp
  rw [hfee]
  change _ = _ * (A.crossing B).fee (ν.map j)
  rw [Profile.fee, Profile.fee, lintegral_map (A.crossing B).measurable.ennreal_ofReal mj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [Profile.crossing_apply, Profile.interaction_shift, ENNReal.ofReal_mul hz.le, j]

end FundamentalCurve.Contact.OverlapLaw
end OAI.NumberTheory.Langlands
