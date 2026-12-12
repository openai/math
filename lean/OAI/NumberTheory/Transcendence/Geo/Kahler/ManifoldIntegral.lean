module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSupport
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Oriented

/-!
# Integration on compact complex manifolds

Define via partition of unity and integration in a chart. Forms can have
mixed degree and the manifold can have mixed dimension; the integral
detects top degree locally. Prove evaluation in any chart for forms
supported there. Derive Stokes and a positivity lemma.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Set Filter Topology MeasureTheory Module Form
open scoped ContDiff ComplexConjugate ComplexOrder

universe u
variable {X : Type u} [TopologicalSpace X] [Plots X]

-- Chart models
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] [Plots F] [IsHolModel F] [MeasurableSpace F] [BorelSpace F]


variable {m n : ℕ} {K L : Set X}

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [IsHolModel E] [MeasurableSpace E] [BorelSpace E] in
lemma compact_chart (e : Chart X E) (ck : IsCompact K) (hs : K ⊆ e.source) :
    IsCompact (e '' K) :=
  ck.image_of_continuousOn (fun _ hx => (e.continuousAt (hs hx)).continuousWithinAt)

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [IsHolModel E] [MeasurableSpace E] [BorelSpace E] in
lemma image_chart (e : Chart X E) (hs : K ⊆ e.source) : e '' K ⊆ e.target :=
  image_subset_iff.mpr (fun _ hx => e.map_source (hs hx))

omit [MeasurableSpace E] [BorelSpace E] in
lemma smooth_chart (e : Chart X E) (α : Form X) :
    ContDiffOn ℝ ∞ (α.eval e.symm) e.target :=
  fun _ hy => (α.contDiffAt_eval (Tests.top (e.symm.smoothAt hy))).contDiffWithinAt

lemma integrable_chart (e : Chart X E) (b : Basis (Fin m) ℝ E)
    (ck : IsCompact K) (hs : K ⊆ e.source) (α : Form X) :
    IntegrableOn (fun y => Ext.eval b (α.eval e.symm y)) (e '' K)
      (coordMeasure (coords b)) :=
  ContinuousOn.integrableOn_compact (compact_chart e ck hs)
    ((Ext.eval b).continuous_of_finiteDimensional.comp_continuousOn
      ((smooth_chart e α).continuousOn.mono (image_chart e hs)))

/-- Integral over a compact set inside a chart. -/
def chartIntegral (e : Chart X E) (b : Basis (Fin m) ℝ E)
    (ck : IsCompact K) (hs : K ⊆ e.source) :
    Form X →ₗ[ℂ] ℂ where
  toFun α := localIntegral b (e '' K) (α.eval e.symm)
  map_add' α β := by
    simp only [localIntegral, eval_add, map_add]
    exact integral_add (integrable_chart e b ck hs α) (integrable_chart e b ck hs β)
  map_smul' c α := by
    simp only [localIntegral, eval_smul, map_smul, integral_smul, RingHom.id_apply]

variable {e : Chart X E} {g : Chart X F}
  {b : Basis (Fin m) ℝ E} {c : Basis (Fin n) ℝ F}

lemma chartIntegral_eq (α : Form X)
    {ck : IsCompact K} {hs : K ⊆ e.source} :
    chartIntegral e b ck hs α = localIntegral b (e '' K) (α.eval e.symm) := by rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
lemma tangent_change {x : X} (he : x ∈ e.source) (hg : x ∈ g.source) :
    ∃ L : E ≃L[ℂ] F, L.toContinuousLinearMap.restrictScalars ℝ =
      fderiv ℝ (g ∘ e.symm) (e x) := by
  have : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ _ _
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ _ _
  let h := e.symm.trans g
  have hx : e x ∈ h.source := by
    rw [RegChart.trans_source]
    exact ⟨e.map_source he, mem_preimage.mpr (by rwa [e.left_inv he])⟩
  exact ⟨h.fderivEquivC hx,
    ((h.regAt hx).analyticAt.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv.symm⟩

lemma chartIntegral_change (hb : Paired b) (hc : Paired c)
    (ck : IsCompact K) (he : K ⊆ e.source) (hg : K ⊆ g.source) (α : Form X) :
    chartIntegral g c ck hg α = chartIntegral e b ck he α := by
  rw [chartIntegral_eq, chartIntegral_eq]
  rcases K.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp [localIntegral]
  have mn : m = n := by
    obtain ⟨L,_⟩ := tangent_change (he hx) (hg hx)
    simpa only [finrank_eq_card_basis b, finrank_eq_card_basis c, Fintype.card_fin] using
      (L.toLinearEquiv.restrictScalars ℝ).finrank_eq
  subst n
  let f := g ∘ e.symm
  have eq (x) (hx : x ∈ K) : f (e x) = g x := congrArg g (e.left_inv (he hx))
  have hmeas := (compact_chart e ck he).measurableSet
  rw [show g '' K = f '' (e '' K) by rw [← image_comp]; exact EqOn.image_eq (fun _ h => (eq _ h).symm)]
  rw [localIntegral_change hb hc hmeas (f' := fderiv ℝ f)]
  · refine setIntegral_congr_fun hmeas ?_
    rintro _ ⟨y,hy,rfl⟩
    dsimp only
    rw [eq y hy, α.eval_chart_change e g (he hy) (hg hy)]
  · rintro _ ⟨y,hy,rfl⟩
    have hf : SmoothAt f (e y) := (g.smoothAt (by rw [e.left_inv (he hy)]; exact hg hy)).comp
      (e.symm.smoothAt (e.map_source (he hy)))
    exact hf.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  · rintro _ ⟨y,hy,rfl⟩ v
    obtain ⟨L,hL⟩ := tangent_change (he hy) (hg hy)
    rw [← hL, J_apply, J_apply]
    exact map_smul L _ _
  · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ h
    rw [eq y hy, eq z hz] at h
    exact congrArg e (by rw [← g.left_inv (hg hy), h, g.left_inv (hg hz)])

lemma chartIntegral_eq_target (b : Basis (Fin m) ℝ E) (ck : IsCompact K) (hs : K ⊆ e.source)
    {α : Form X} (h : α.SupportedIn K) :
    chartIntegral e b ck hs α = localIntegral b e.target (α.eval e.symm) := by
  rw [chartIntegral_eq]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet
    (image_chart e hs) ?_
  intro y hy
  rw [h.chart e y hy.1 hy.2, map_zero]

lemma chartIntegral_compatible [T2Space X] (hb : Paired b) (hc : Paired c)
    (ck : IsCompact K) (he : K ⊆ e.source) (cl : IsCompact L) (hg : L ⊆ g.source)
    {α : Form X} (hk : α.SupportedIn K) (hl : α.SupportedIn L) :
    chartIntegral g c cl hg α = chartIntegral e b ck he α := by
  have h := chartIntegral_change hb hc (ck.inter cl)
    (inter_subset_left.trans he) (inter_subset_right.trans hg) α
  rwa [chartIntegral_eq_target _ _ _ hl, chartIntegral_eq_target _ _ _ hk,
    ← chartIntegral_eq_target _ (ck.inter cl) (inter_subset_right.trans hg) (hk.inter hl),
    ← chartIntegral_eq_target _ (ck.inter cl) (inter_subset_left.trans he) (hk.inter hl)]

lemma chartIntegral_stokes (b : Basis (Fin m) ℝ E) (ck : IsCompact K) (hs : K ⊆ e.source)
    {α : Form X} (h : α.SupportedIn K) :
    chartIntegral e b ck hs (d α) = 0 := by
  rw [chartIntegral_eq, ← localIntegral_stokes b e.open_target (compact_chart e ck hs)
    (image_chart e hs) (smooth_chart e α) (h.chart e)]
  exact setIntegral_congr_fun (compact_chart e ck hs).measurableSet fun _ hy =>
    congrArg (Ext.eval b) (eval_d _ (Tests.top (e.symm.smoothAt (image_chart e hs hy))))

/-! ### Partition of unity

Build one in which each summand admits factorization using a second cutoff,
supported in a chart on a coordinate cube. These extra properties used for
Fredholm arguments later.
-/

/-- A piece of our partition. -/
structure Patch (X : Type*) [TopologicalSpace X] [Plots X] where
  n : ℕ
  e : Chart X (Cn n)
  m : ℕ
  b : Basis (Fin m) ℝ (Cn n)
  paired : Paired b
  K : Set X
  compact : IsCompact K
  sub : K ⊆ e.source
  side : e '' K ⊆ cube (coords b)
  q : X → ℝ
  smooth_q : ∀ x, SmoothAt q x
  nonneg_q : ∀ x, 0 ≤ q x
  p : X → ℝ
  smooth_p : ∀ x, SmoothAt p x
  outside : ∀ x ∉ K, p x = 0 ∧ q x = 0
  pq : ∀ x, p x * q x = q x

private lemma exists_small [CManifold X] (x : X) :
    ∃ (n : ℕ) (e : Chart X (Cn n)) (m : ℕ) (b : Basis (Fin m) ℝ (Cn n)) (U : Set X),
      Paired b ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧ MapsTo e U (cube (coords b)) := by
  obtain ⟨n,g,hg⟩ := CManifold.exists_dim x
  let e := g.trans (RegChart.ofHomeomorph (Homeomorph.subRight (g x))
    (fun _ => regAt_id.sub regAt_const) (fun _ => regAt_id.add regAt_const))
  have he : x ∈ e.source := by
    rw [RegChart.trans_source]
    exact ⟨hg, trivial⟩
  have ex : e x = 0 := sub_self _
  obtain ⟨b,hb⟩ := exists_paired (Cn n)
  have h : ∀ᶠ y in 𝓝 x, e y ∈ cube (coords b) := by
    unfold cube
    refine eventually_all.mpr (fun i => ?_)
    have c : ContinuousAt (fun y => coords b (e y) i) x :=
      (continuous_apply i).continuousAt.comp ((coords b).continuous.continuousAt.comp (e.continuousAt he))
    exact c (isOpen_Ioo.mem_nhds (by norm_num [ex]))
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds he) h)
  exact ⟨n,e,_,b,U,hb,ho,hx, fun _ hy => (hs hy).1, fun _ hy => (hs hy).2⟩

theorem exists_patches (X : Type u) [TopologicalSpace X] [Plots X]
    [CManifold X] [T2Space X] [CompactSpace X] :
    ∃ (ι : Type u) (_ : Fintype ι) (P : ι → Patch X),
      ∀ x, ∑ i, (P i).q x = 1 := by
  choose n e m b U hb op hx hs side using fun x : X => exists_small x
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U op (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨f,sm,sub⟩ := exists_partition isClosed_univ (fun i : I => U i) (fun i => op i) (by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩, h⟩)
  have ex (i : I) : ∃ P : Patch X, P.q = f i := by
    obtain ⟨p,hp,sp,_,eq⟩ := exists_bump_closed (isClosed_tsupport (f i))
      ((op i).mem_nhdsSet.mpr (sub i))
    have pq (x) : p x * f i x = f i x := by
      by_cases h : f i x = 0
      · rw [h, mul_zero]
      · rw [(eventually_nhdsSet_iff_forall.mp eq x (subset_closure h)).self_of_nhds]
        exact one_mul _
    refine ⟨⟨n i,e i,m i,b i,hb i,tsupport p,(isClosed_tsupport _).isCompact,sp.trans (hs i),
      image_subset_iff.mpr (fun _ h => side i (sp h)),f i,sm i,f.nonneg i,p,hp,?_,pq⟩,rfl⟩
    intro x hx
    have : p x = 0 := by_contra fun h => hx (subset_closure h)
    exact ⟨this, by rw [← pq, this, zero_mul]⟩
  choose P hP using ex
  refine ⟨I, inferInstance, P, fun x => ?_⟩
  simp only [hP]
  simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)

namespace Patch

variable (P : Patch X)

/-- Piece of the partition as operator on forms. -/
def cut : Form X →ₗ[ℂ] Form X :=
  LinearMap.mulLeft ℂ (ofFun (fun x => (P.q x : ℂ)) (fun x _ => (P.smooth_q x).ofReal))

-- more general than needed (allow smooth models)
lemma eval_cut {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [Plots D] [IsSmoothModel D]
    (α : Form X) {r : D → X} {t : D} (h : SmoothAt r t) :
    (P.cut α).eval r t = (P.q (r t) : ℂ) • α.eval r t := by
  erw [cut, LinearMap.mulLeft_apply, eval_mul, eval_ofFun (Tests.top h), Algebra.smul_def]

lemma supported_cut (α : Form X) : (P.cut α).SupportedIn P.K := by
  rintro x hx _ _ _ rfl h
  rw [P.eval_cut α h, (P.outside _ hx).2, Complex.ofReal_zero, zero_smul, eval_zero]

lemma cut_supported {α : Form X} (h : α.SupportedIn K) : (P.cut α).SupportedIn K :=
  h.mul_left _

lemma sum_cut {ι : Type*} [Fintype ι] (P : ι → Patch X)
    (h : ∀ x, ∑ i, (P i).q x = 1) (α : Form X) :
    ∑ i, (P i).cut α = α := by
  ext _ r t hr
  simp only [eval_sum, eval_cut _ _ hr.smoothAt, ← Finset.sum_smul, ← Complex.ofReal_sum,
    h, Complex.ofReal_one, one_smul]

end Patch

variable [CManifold X] [T2Space X] [CompactSpace X]

private theorem existsIntegral (X : Type u) [TopologicalSpace X] [Plots X]
    [CManifold X] [T2Space X] [CompactSpace X] :
    ∃ ℓ : Form X →ₗ[ℂ] ℂ, ∃ (ι : Type u) (_ : Fintype ι) (P : ι → Patch X),
      (∀ x, ∑ i, (P i).q x = 1) ∧ ∀ α, ℓ α =
        ∑ i, chartIntegral (P i).e (P i).b (P i).compact (P i).sub ((P i).cut α) := by
  obtain ⟨ι,inst,P,h⟩ := exists_patches X
  exact ⟨∑ i, (chartIntegral (P i).e (P i).b (P i).compact (P i).sub).comp (P i).cut,
    ι,inst,P,h,fun α => LinearMap.sum_apply ..⟩

/-- Integral over a compact complex manifold. -/
def manifoldIntegral : Form X →ₗ[ℂ] ℂ := (existsIntegral X).choose

theorem manifoldIntegral_chart (e : Chart X E) (hb : Paired b)
    (ck : IsCompact K) (sub : K ⊆ e.source)
    {α : Form X} (h : α.SupportedIn K) :
    manifoldIntegral α = chartIntegral e b ck sub α := by
  obtain ⟨ι,_,P,hs,eq⟩ := (existsIntegral X).choose_spec
  calc
    _ = ∑ i, chartIntegral e b ck sub ((P i).cut α) := (eq α).trans
      (Finset.sum_congr rfl (fun i _ =>
        chartIntegral_compatible hb (P i).paired _ _ _ _
          ((P i).cut_supported h) ((P i).supported_cut α)))
    _ = _ := by rw [← map_sum, Patch.sum_cut P hs]

theorem manifoldIntegral_eq (e : Chart X E) (hb : Paired b)
    (ck : IsCompact K) (sub : K ⊆ e.source)
    {α : Form X} (h : α.SupportedIn K) :
    manifoldIntegral α = localIntegral b (e '' K) (α.eval e.symm) :=
  (manifoldIntegral_chart e hb ck sub h).trans (chartIntegral_eq α)

theorem manifoldIntegral_stokes (α : Form X) : manifoldIntegral (d α) = 0 := by
  obtain ⟨ι,_,P,hs⟩ := exists_patches X
  rw [← Patch.sum_cut P hs α, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    (manifoldIntegral_chart _ (P i).paired (P i).compact (P i).sub
      (((P i).supported_cut α).d (P i).compact.isClosed)).trans
        (chartIntegral_stokes _ _ _ ((P i).supported_cut α))

theorem manifoldIntegral_bar (α : Form X) :
    manifoldIntegral (bar α) = conj (manifoldIntegral α) := by
  obtain ⟨ι,_,P,hs⟩ := exists_patches X
  rw [← Patch.sum_cut P hs α]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [manifoldIntegral_eq _ (P i).paired (P i).compact (P i).sub ((P i).supported_cut α).bar,
    manifoldIntegral_eq _ (P i).paired (P i).compact (P i).sub ((P i).supported_cut α)]
  simp only [localIntegral, eval_bar, Ext.eval_bar, integral_conj]

theorem manifoldIntegral_congr {α β : Form X}
    (h : ∀ {n} (e : Chart X (Cn n)) {m} (b : Basis (Fin m) ℝ (Cn n)), Paired b →
      ∀ y ∈ e.target, Ext.eval b (α.eval e.symm y) = Ext.eval b (β.eval e.symm y)) :
    manifoldIntegral α = manifoldIntegral β := by
  obtain ⟨ι,_,P,_,eq⟩ := (existsIntegral X).choose_spec
  rw [manifoldIntegral, eq, eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chartIntegral_eq, chartIntegral_eq]
  refine setIntegral_congr_fun (compact_chart _ (P i).compact (P i).sub).measurableSet ?_
  intro y hy
  have h' := image_chart _ (P i).sub hy
  dsimp only
  rw [(P i).eval_cut α ((P i).e.symm.smoothAt h'), (P i).eval_cut β ((P i).e.symm.smoothAt h'),
    map_smul, map_smul, h _ _ (P i).paired y h']

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma pure_n {d : ℕ} (hd : PureDim X d) (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) :
    d = n :=
  (hd _).unique ⟨e, e.map_target hy⟩

lemma cn_dim (n) : finrank ℂ (Cn n) = n := by
  simp only [Cn, finrank_pi, Fintype.card_fin]

theorem manifoldIntegral_top {d : ℕ} (hd : PureDim X d) (α : Form X) :
    manifoldIntegral (proj (2 * (d : ℤ)) α) = manifoldIntegral α := by
  apply manifoldIntegral_congr
  intro n e m b _ y hy
  rw [eval_proj, Ext.eval_proj, ite_eq_left]
  rw [pure_n hd e hy]
  exact_mod_cast (by simpa only [real_dim, cn_dim, Fintype.card_fin] using
    finrank_eq_card_basis b : 2 * n = m)

theorem manifoldIntegral_pos (α : Form X)
    (h : ∀ {n} (e : Chart X (Cn n)) {m} (b : Basis (Fin m) ℝ (Cn n)), Paired b →
      ∀ y ∈ e.target, 0 ≤ Ext.eval b (α.eval e.symm y))
    (x : X)
    (hp : ∀ {n} (e : Chart X (Cn n)) {m} (b : Basis (Fin m) ℝ (Cn n)), Paired b →
      x ∈ e.source → 0 < Ext.eval b (α.eval e.symm (e x))) :
    0 < manifoldIntegral α := by
  obtain ⟨ι,_,P,hs,eq⟩ := (existsIntegral X).choose_spec
  have nn (p : Patch X) y (hy : y ∈ p.e.target) :
      0 ≤ Ext.eval p.b ((p.cut α).eval p.e.symm y) := by
    rw [p.eval_cut _ (p.e.symm.smoothAt hy), map_smul]
    exact mul_nonneg ⟨p.nonneg_q _, rfl⟩ (h _ _ p.paired y hy)
  rw [manifoldIntegral, eq]
  simp only [chartIntegral_eq]
  refine Finset.sum_pos' (fun i _ =>
    localIntegral_nonneg (compact_chart _ (P i).compact (P i).sub).measurableSet
      (fun _ hy => nn (P i) _ (image_chart _ (P i).sub hy))) ?_
  obtain ⟨i,hi,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, (P i).q x ≠ 0 by rw [hs]; exact one_ne_zero)
  have hi' := lt_of_le_of_ne ((P i).nonneg_q x) ne.symm
  have hx : x ∈ (P i).K := by_contra fun hn => hi'.ne' ((P i).outside x hn).2
  have hx' := (P i).sub hx
  have hy := (P i).e.map_source hx'
  refine ⟨i, hi, localIntegral_pos (P i).e.open_target
    (compact_chart _ (P i).compact (P i).sub) (image_chart _ (P i).sub)
    (smooth_chart _ _) (((P i).supported_cut α).chart _) (nn (P i)) ⟨_, hy, ?_⟩⟩
  rw [(P i).eval_cut _ ((P i).e.symm.smoothAt hy), (P i).e.left_inv hx', map_smul]
  exact mul_pos ⟨hi', rfl⟩ (hp _ _ (P i).paired hx')

omit [NormedSpace ℂ E] [Plots E] [IsHolModel E] [MeasurableSpace E] [BorelSpace E] in
lemma exists_eval_one (b : Basis (Fin m) ℝ E) : ∃ a, Ext.eval b a = 1 := by
  obtain ⟨a,h⟩ := Ext.toAlt_surjective m
    (Complex.ofRealCLM.toLinearMap.compAlternatingMap b.det)
  exact ⟨a, by rw [← Ext.toAlt_apply, h]; change (b.det b : ℂ) = _; rw [b.det_self, Complex.ofReal_one]⟩

theorem exists_manifoldIntegral_one {d : ℕ} (hd : PureDim X d)
    {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ K ⊆ s, IsCompact K ∧ ∃ α : Form X, α.HasDeg (2 * (d : ℤ)) ∧
      α.SupportedIn K ∧ manifoldIntegral α = 1 := by
  obtain ⟨e,hx⟩ := hd x
  obtain ⟨b,hb⟩ := exists_paired (Cn d)
  obtain ⟨a,ha⟩ := exists_eval_one b
  obtain ⟨f,sm,supp,cpt,rg,eq⟩ := exists_bump (inter_mem (e.open_source.mem_nhds hx) hs)
  have sub := supp.trans inter_subset_left
  let A (y) := (f (e.symm y) : ℂ) • a
  have hA : SmoothOn A e.target := fun _ hy =>
    ((sm _).ofReal.comp (e.symm.smoothAt hy)).smul regAt_const
  obtain ⟨α,hα,eα⟩ := exists_supportedIn_chart e (isClosed_tsupport _) sub A hA (by
    intro y hy hn
    have : f (e.symm y) = 0 := by_contra (fun h => hn ⟨_, subset_closure h, e.right_inv hy⟩)
    simp [A, this])
  have ev y (hy : y ∈ e.target) :
      Ext.eval b (α.eval e.symm y) = (f (e.symm y) : ℂ) := by
    rw [eα y hy]; unfold A; rw [map_smul, ha, smul_eq_mul, mul_one]
  have hp : 0 < manifoldIntegral α := by
    rw [manifoldIntegral_eq e hb cpt sub hα]
    have hy := e.map_source hx
    refine localIntegral_pos e.open_target (compact_chart _ cpt sub) (image_chart _ sub)
      (smooth_chart _ _) (hα.chart _) (fun z hz => by rw [ev z hz]; exact ⟨(rg _).1,rfl⟩) ⟨_,hy,?_⟩
    rw [ev _ hy, e.left_inv hx, eq.eq_of_nhds]
    exact ⟨zero_lt_one, rfl⟩
  refine ⟨_, supp.trans inter_subset_right, cpt,
    proj _ ((manifoldIntegral α)⁻¹ • α), hasDeg_proj .., (hα.smul _).proj _, ?_⟩
  rw [manifoldIntegral_top hd, map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']

end OAI.NumberTheory.Transcendence.Analytic.Kahler
