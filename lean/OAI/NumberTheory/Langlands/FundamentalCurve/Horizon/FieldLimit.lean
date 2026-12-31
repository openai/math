module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Horizon.OrbitsTransfer
public import OAI.NumberTheory.Langlands.PrimeHorizon.Horizon
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# Field horizon law

Starting from prime motion laws on separating levels, transfer the vague
limit first on those levels and then to full tests. This is the restriction
argument of (fc:orb:degree-one), packaged via finite sums over cosets.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Horizon

open TimeGroup Set Topology _root_.MeasureTheory ArithmeticIntersections
open _root_.Filter hiding map

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {z : FinPlace F → ZF K ι} {f : ZF K ι → ℝ}

/-- At one level, all but finitely many primes are good and have the correct
stabilizer distribution (we need only that the measure lives on the projected
slice and has mass one). -/
@[expose] def HasLaw (q : LieQuotient K) : Prop :=
  ∃ ν : Nat.Primes → Measure q.G,
    HorizonLaw ν ∧
    ∀ᶠ p in cofinite,
      goodPrime K (FinPlace.ratEquiv.symm p) {k | q.proj k = 1} ∧
      IsProbabilityMeasure (ν p) ∧
      ∀ᵐ g ∂ν p, ∃ (x : PlacePt K), x.rational = FinPlace.ratEquiv.symm p ∧
        ∃ k, (Multiplicative.ofAdd (logPrime p), k) ∈ x.D ∧ q.proj k = g

variable (K) in
/-- Enough prime laws. -/
@[expose] def EnoughLaws : Prop :=
  ∀ U ∈ 𝓝 (1 : K), ∃ q : LieQuotient K, (q.kernel : Set K) ⊆ U ∧ HasLaw q

omit [Stabilizers K] in
private lemma descend (q : LieQuotient K) (g : TimeGroup K → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g)
    (h : ∀ x y, map q.proj x = map q.proj y → g x = g y) :
    ∃ G : TimeGroup q.G → ℝ, Continuous G ∧ HasCompactSupport G ∧
      ∀ x, G (map q.proj x) = g x := by
  have hp : IsProperMap (map q.proj) :=
    isProperMap_id.prodMap q.proj.continuous.isProperMap
  have hs : Function.Surjective (map q.proj) := by
    rintro ⟨t, y⟩
    obtain ⟨k, rfl⟩ := q.proj_surjective y
    exact ⟨(t,k), rfl⟩
  have hq := hp.isClosedMap.isQuotientMap hp.continuous hs
  choose s hsec using hs
  let G := g ∘ s
  have he x : G (map q.proj x) = g x := h _ _ (hsec _)
  refine ⟨G, hq.continuous_iff.mpr ?_, .of_support_subset_isCompact
    (hc.image hp.continuous) ?_, he⟩
  · rwa [show G ∘ map q.proj = g from funext he]
  · exact fun y hy => ⟨s y, subset_closure hy, hsec y⟩

variable (hz : ∀ v, z v ∈ frobs K ι v)
include hz

private lemma far (hc : HasCompactSupport f) (q : LieQuotient K)
    (ν : Nat.Primes → Measure q.G)
    (G : TimeGroup q.G → ℝ) (hG : HasCompactSupport G)
    (h : ∀ᶠ p in cofinite, ∀ t,
      ∫ g, G (Multiplicative.ofAdd (logPrime p - t), g) ∂ν p =
      ∑' v : above F p, f (pan t (z v))) :
    horizonSum ν G =ᶠ[atTop] avg z f := by
  obtain ⟨B, hB⟩ := exists_time_bound hG
  obtain ⟨C, hC⟩ := exists_time_bound hc
  let P (p : Nat.Primes) (t : ℝ) :=
    ∫ g, G (Multiplicative.ofAdd (logPrime p - t), g) ∂ν p =
      ∑' v : above F p, f (pan t (z v))
  let S := {p | ¬ ∀ t, P p t}
  have hs : S.Finite := h
  have hbad : ∀ᶠ t in atTop, ∀ p ∈ S, P p t := by
    refine (eventually_all_finite hs).mpr fun p _ => ?_
    filter_upwards [eventually_gt_atTop (logPrime p + B),
      eventually_gt_atTop (logPrime p + C)] with t h₁ h₂
    have he (g) : G (Multiplicative.ofAdd (logPrime p - t), g) = 0 := by
      by_contra hne
      have hb : -B ≤ logPrime p - t := (abs_le.mp (hB _ hne)).1
      linarith
    have hv (v : above F p) : f (pan t (z v)) = 0 := by
      by_contra hne
      have hb : -C ≤ (z v).1.toAdd - t := (abs_le.mp (hC _ hne)).1
      rw [(hz _).1, v.2.2, v.2.1] at hb
      unfold logPrime at h₂
      linarith
    simp only [P, he, hv, integral_zero, tsum_zero]
  filter_upwards [hbad] with t ht
  rw [avg_eq hz hc]
  refine tsum_congr fun p => congrArg (deltaPrime p * ·) (show P p t from ?_)
  by_cases hp : ∀ t, P p t
  · exact hp t
  · exact ht p hp

variable [MeasurableSpace K] [BorelSpace K]

private theorem field_limit (hf : Continuous f) (hc : HasCompactSupport f)
    (hcen : ∀ a b, f (a * b * a⁻¹) = f b)
    (q : LieQuotient K) (hl : HasLaw q)
    (hq : ∀ k, q.proj k = 1 → k ∈ KF K ι)
    (he : ∀ a b, map q.proj (incl (KF K ι) a) = map q.proj (incl (KF K ι) b) →
      f a = f b) :
    Tendsto (avg z f) atTop (𝓝 (∫ y, f y ∂kappa (KF K ι))) := by
  obtain ⟨ν, hν, hevt⟩ := hl
  obtain ⟨G, hG, hGc, heq⟩ := descend q _ (continuous_tr hf) (compactSupport_tr hc)
    (tr_eq q.proj hq he)
  have ht := hν G hG hGc
  have hm := kappa_preserving q.proj q.proj_surjective
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hG.aestronglyMeasurable] at ht
  simp_rw [heq] at ht
  rw [integral_tr hf hc] at ht
  refine ht.congr' (far hz hc q ν G hGc ?_)
  filter_upwards [hevt] with p hp
  intro t
  obtain ⟨hg, hprob, hs⟩ := hp
  refine Eq.trans (integral_congr_ae (g := fun _ => ∑' v : above F p, f (pan t (z v))) ?_)
    (by simp)
  filter_upwards [hs]
  rintro _ ⟨x, hx, k, hk, rfl⟩
  exact (heq (_, k)).trans (tr_eq_sum t q.proj he hcen hx hg hq hk z (fun v _ => hz v))

omit hz [Stabilizers K] in
private lemma envelope {X Y : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group Y] [TopologicalSpace Y]
    (π : X →ₜ* Y) (hp : IsProperMap π)
    {f : X → ℝ} (hf : Continuous f) (hc : ∀ a b, f (a * b * a⁻¹) = f b) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ a b, g (a * b * a⁻¹) = g b) ∧ f ≤ g ∧
      (∀ x y, π x = π y → g x = g y) ∧
      ∀ x, ∃ y, π y = π x ∧ g x = f y := by
  have hh (x : X) := (hp.isCompact_preimage isCompact_singleton).exists_isMaxOn
    ⟨x, mem_preimage.mpr (mem_singleton (π x))⟩ hf.continuousOn
  choose y hy hmax using hh
  change ∀ x, π (y x) = π x at hy
  have hconj (a b : X) : f (y b) ≤ f (y (a * b * a⁻¹)) := by
    rw [← hc a (y b)]
    exact hmax _ (show π _ = π _ by simp only [map_mul, hy])
  refine ⟨f ∘ y, ?_, fun a b => le_antisymm ?_ (hconj a b), fun x => hmax x rfl,
    fun x z he => le_antisymm (hmax z ((hy x).trans he)) (hmax x ((hy z).trans he.symm)),
    fun x => ⟨_, hy x, rfl⟩⟩
  · rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_order.2
    constructor
    · intro b hb
      have ht : Continuous (fun z => f (y x * x⁻¹ * z)) := by fun_prop
      have hb' : b < f (y x * x⁻¹ * x) := by simpa using hb
      filter_upwards [(ht.tendsto x).eventually (lt_mem_nhds hb')] with z hz
      exact lt_of_lt_of_le hz (hmax z (show π _ = π _ by simp [hy]))
    · intro b hb
      let s := π '' (f ⁻¹' Ici b)
      have hs : IsClosed s := hp.isClosedMap _ (isClosed_Ici.preimage hf)
      have hx : π x ∈ sᶜ := by
        rintro ⟨z, hz, he⟩
        exact hb.not_ge ((show b ≤ f z from hz).trans (hmax x he))
      filter_upwards [hp.continuous.tendsto x (hs.isOpen_compl.mem_nhds hx)] with z hz
      by_contra! h
      exact hz ⟨_, h, hy z⟩
  · simpa [mul_assoc] using hconj a⁻¹ (a * b * a⁻¹)

private theorem upper (hl : EnoughLaws K)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hcen : ∀ a b, f (a * b * a⁻¹) = f b)
    {b : ℝ} (hb : (∫ y, f y ∂kappa (KF K ι)) < b) :
    ∀ᶠ t in atTop, avg z f t < b := by
  let H := KF K ι
  let μ := kappa H
  let S : Set (TimeGroup H) := Prod.fst ⁻¹' (Prod.fst '' tsupport f)
  have hS : IsCompact S :=
    isProperMap_fst_of_compactSpace.isCompact_preimage (hc.image continuous_fst)
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * μ.real S < b - ∫ y, f y ∂μ := by
    have h : (0 : ℝ) * μ.real S < b - ∫ y, f y ∂μ := by simpa using hb
    exact ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
      (((continuous_id'.mul continuous_const).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.eventually (gt_mem_nhds h))).exists
  let B := S ×ˢ S ∩ ({p | p.1.1 = p.2.1} ∩ {p | ε ≤ f p.2 - f p.1})
  have hB : IsCompact B := (hS.prod hS).inter_right
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))
  let C := (fun p : TimeGroup H × TimeGroup H => ((p.2.2 / p.1.2 : H) : K)) '' B
  have hC : IsClosed C := (hB.image (by fun_prop)).isClosed
  have hne : 1 ∈ Cᶜ := by
    rintro ⟨⟨x, y⟩, ⟨-, he, hb⟩, h⟩
    have hy : y.2 / x.2 = 1 := Subtype.ext h
    obtain rfl : x = y := Prod.ext he (div_eq_one.mp hy).symm
    exact hε.not_ge (by simpa using hb)
  obtain ⟨q, hq, hlq⟩ := hl _ ((H.isOpen.inter hC.isOpen_compl).mem_nhds
    (show 1 ∈ _ from ⟨H.one_mem, hne⟩))
  let π := (map q.proj).comp (incl H)
  have hp : IsProperMap π :=
    isProperMap_id.prodMap (q.proj.continuous.comp continuous_subtype_val).isProperMap
  obtain ⟨g, hg, hgcen, hle, he, hval⟩ := envelope π hp hf hcen
  have hsupp : Function.support g ⊆ S := by
    intro x hx
    obtain ⟨y, hy, hy'⟩ := hval x
    exact ⟨y, subset_closure (show f y ≠ 0 from hy' ▸ hx), congrArg (fun z : TimeGroup q.G => z.1) hy⟩
  have hgc := HasCompactSupport.of_support_subset_isCompact hS hsupp
  have ht := field_limit hz hg hgc hgcen q hlq
    (fun k hk => (hq ((q.proj_eq_one k).mp hk)).1) he
  have hb' : (∫ y, g y ∂μ) < b := by
    have hz : (∫ y, g y ∂μ) - (∫ y, f y ∂μ) ≤ ε * μ.real S := by
      rw [← integral_sub (hg.integrable_of_hasCompactSupport hgc)
        (hf.integrable_of_hasCompactSupport hc)]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
      · apply le_trans (le_abs_self _)
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top ?_
        intro x hx
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hle x))]
        obtain ⟨y, hy, hv⟩ := hval x
        rw [hv]
        by_contra! hd
        have ht : y.1 = x.1 := congrArg (fun z : TimeGroup q.G => z.1) hy
        have hys : y ∈ S := by simpa [S, ht] using hx
        have hk : ((y.2 : K) / (x.2 : K)) ∈ q.kernel :=
          (q.proj_eq ..).mp (congrArg (fun z : TimeGroup q.G => z.2) hy)
        exact (hq hk).2 ⟨(x,y), ⟨⟨hx,hys⟩, ht.symm, hd.le⟩, rfl⟩
      · intro x hx
        have hf0 : f x = 0 := by_contra fun h => hx ⟨x, subset_closure h, rfl⟩
        have hg0 : g x = 0 := by_contra fun h => hx (hsupp h)
        rw [hf0, hg0, sub_self]
    exact sub_lt_sub_iff_right _ |>.mp (hz.trans_lt hsmall)
  filter_upwards [ht.eventually (gt_mem_nhds hb')] with t ht
  exact (avg_mono hz hc hgc hle t).trans_lt ht

theorem limit (hl : EnoughLaws K)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hcen : ∀ a b, f (a * b * a⁻¹) = f b) :
    Tendsto (avg z f) atTop (𝓝 (∫ y, f y ∂kappa (KF K ι))) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun _ => upper hz hl hf hc hcen⟩
  have hneg (a y) : (-f) (a * y * a⁻¹) = (-f) y := congrArg Neg.neg (hcen a y)
  simpa [avg_neg] using upper hz hl hf.neg hc.neg hneg (b := -b) (by simpa [integral_neg])

omit hz in
theorem EnoughLaws.horizon (hl : EnoughLaws K) : PrimeHorizon K := by
  classical
  constructor
  intro F _ _ ι S hS z hz f hf hc hcen
  have hex (v) : ∃ y ∈ frobs K ι v, v ∈ S → y = z v := by
    by_cases hv : v ∈ S
    · exact ⟨_, hz v hv, fun _ => rfl⟩
    · obtain ⟨y, hy⟩ := nonempty_frobs K ι v
      exact ⟨_, hy, fun h => (hv h).elim⟩
  choose y hy he using hex
  let μ := kappa (KF K ι)
  let terms (g : ZF K ι → ℝ) (t : ℝ) (v : S) : ℂ :=
    (weight v.val * g (pan t (y v)) : ℝ)
  have ht (g : ZF K ι → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
      (h : ∀ a b, g (a * b * a⁻¹) = g b) :
      Tendsto (fun t => ∑' v, terms g t v) atTop (𝓝 ((∫ x, g x ∂μ : ℝ) : ℂ)) := by
    simp only [terms, ← Complex.ofReal_tsum]
    exact (tendsto_of_avg hy hS hg hgc (limit hy hl hg hgc h)).ofReal
  have hs {g} (hg : HasCompactSupport g) (t) : Summable (terms g t) :=
    ((summable hy hg t).subtype S).mapL Complex.ofRealCLM
  have hre : HasCompactSupport (fun x => (f x).re) := hc.comp_left rfl
  have him : HasCompactSupport (fun x => (f x).im) := hc.comp_left rfl
  have h₁ := ht (fun x => (f x).re) (Complex.continuous_re.comp hf) hre (fun a b => congrArg Complex.re (hcen a b))
  have h₂ := ht (fun x => (f x).im) (Complex.continuous_im.comp hf) him (fun a b => congrArg Complex.im (hcen a b))
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport hc
  rw [show (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re from integral_re hi] at h₁
  rw [show (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im from integral_im hi] at h₂
  have ht' := h₁.add (h₂.mul_const Complex.I)
  rw [Complex.re_add_im] at ht'
  refine ht'.congr (fun t => ?_)
  rw [← tsum_mul_right, ← (hs hre t).tsum_add ((hs him t).mul_right Complex.I)]
  apply tsum_congr
  intro v
  have hv : (Multiplicative.ofAdd (-t), 1) * z v = pan t (y v) := by
    rw [he v v.2]
    apply Prod.ext <;> simp [pan, div_eq_mul_inv, mul_comm]
  dsimp only [terms]
  rw [hv, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add,
    Complex.re_add_im, Complex.real_smul]
  rfl

omit hz in
theorem EnoughLaws.distribution (hl : EnoughLaws K) : PrimeDistribution K := by
  constructor
  · intro F _ _ ι U hU
    have hU' : U ∈ comap Subtype.val (𝓝 (1 : K)) := by
      have hN : 𝓝 (1 : KF K ι) = comap Subtype.val (𝓝 (1 : K)) :=
        nhds_subtype (KF K ι : Set K) (1 : KF K ι)
      exact hN ▸ hU
    obtain ⟨V, hV, hVU⟩ := hU'
    obtain ⟨q, hq, ν, -, he⟩ := hl _ hV
    have ht : Tendsto FinPlace.p (cofinite (α := FinPlace F)) cofinite :=
      .cofinite_of_finite_preimage_singleton fun p =>
        (FinPlace.placesOver F p).finite_toSet.subset
          (fun v hv => (FinPlace.mem_placesOver ..).mpr hv)
    filter_upwards [ht.eventually he] with v hv
    exact fun x hx k hk => hVU (hq ((q.proj_eq_one _).mp
      (hv.1 x (rational_of_place hx) k hk)))
  intro F _ _ ι U ho hn S hS
  choose z hz using nonempty_frobs K ι
  let H := KF K ι
  obtain ⟨x₀, hx₀⟩ := hn
  obtain ⟨b, hb, hb0, hbc, hbpos⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton ho.isClosed_compl
      (disjoint_singleton_left.mpr (show x₀ ∉ Uᶜ from fun h => h hx₀))
  let g (x : TimeGroup H) (k : H) := b ((1,k) * x * (1,k)⁻¹)
  have hg : Continuous (Function.uncurry g) := by unfold Function.uncurry g; fun_prop
  choose k _ hk using fun x => isCompact_univ.exists_isMaxOn univ_nonempty
    (show Continuous (g x) from hg.comp (show Continuous (fun k => (x,k)) by fun_prop)).continuousOn
  let f x := g x (k x)
  have hub x s : g x s ≤ f x := hk x (mem_univ s)
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · have : Continuous (fun y => g y (k x)) := hg.comp (show Continuous (fun y => (y,k x)) by fun_prop)
      filter_upwards [(this.tendsto x).eventually (lt_mem_nhds hr)] with y hy
      exact hy.trans_le (hub ..)
    · have hcl := isClosedMap_fst_of_compactSpace _ (isClosed_le
        (continuous_const (y := r)) hg)
      have hx : x ∈ (Prod.fst '' {p | r ≤ Function.uncurry g p})ᶜ := by
        rintro ⟨⟨_, s⟩, h, rfl⟩
        exact hr.not_ge ((show r ≤ g _ s from h).trans (hub ..))
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
      exact lt_of_not_ge (fun h => hy ⟨(y, k y), h, rfl⟩)
  have hfc : HasCompactSupport f := by
    obtain ⟨C, hC⟩ := exists_time_bound hbc
    exact compactSupport_of_time_bound (C := C) (fun x h => by simpa using hC _ h)
  have hle (a x : TimeGroup H) : f (a * x * a⁻¹) ≤ f x := by
    let r := k (a * x * a⁻¹)
    refine le_trans ?_ (hub x (r * a.2))
    change b _ ≤ b _
    apply le_of_eq
    congr 1
    exact Prod.ext (by simp [mul_comm]) (by simp [r, mul_assoc])
  have hcen (a x) : f (a * x * a⁻¹) = f x :=
    le_antisymm (hle a x) (by simpa [mul_assoc] using hle a⁻¹ (a*x*a⁻¹))
  have hp : 0 < ∫ x, f x ∂kappa H := by
    refine integral_pos_of_integrable_nonneg_nonzero hf
      (hf.integrable_of_hasCompactSupport hfc) (fun _ => (hbpos _).1)
      (lt_of_lt_of_le ?_ (hub x₀ 1)).ne'
    have hv : b x₀ = 1 := hb rfl
    simp [g, show ((1,1) : TimeGroup H) = 1 from rfl, hv]
  filter_upwards [(tendsto_of_avg hz hS hf hfc (limit hz hl hf hfc hcen)).eventually
    (lt_mem_nhds hp)] with t ht
  obtain ⟨v, hv⟩ : ∃ v : S, f (pan t (z v)) ≠ 0 := by
    by_contra! h
    simp [h] at ht
  let a : TimeGroup H := (1, k (pan t (z v)))
  refine ⟨v, v.2, _, conj_mem_frobs (hz v) a, ?_⟩
  rw [show (Multiplicative.ofAdd (-t), 1) * (a * z v * a⁻¹) =
    a * pan t (z v) * a⁻¹ from Prod.ext (by simp [pan, a, div_eq_mul_inv, mul_comm])
      (by simp [pan])]
  exact not_not.mp fun h => hv (hb0 h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Horizon
