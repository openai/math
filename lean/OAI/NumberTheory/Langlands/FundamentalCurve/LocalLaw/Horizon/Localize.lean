module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Rays
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField.RealFieldBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialOps

/-!
# Testing at one address

A localizing net of tests to obtain radial laws for waves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open _root_.MeasureTheory Kernel
open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]

variable {E : Experiments D} {F : RealField D G} {c : ℝ → G} {d : UDual G → ℝ}

attribute [local irreducible] score

/-- Uniform convergence of (eventually continuous) functions. -/
structure Approx {ι : Type} (L : Filter ι) {Z : Type} [TopologicalSpace Z]
    (s : ι → Z → ℝ) (f : Z → ℝ) : Prop where
  continuous : Continuous f
  event : ∀ᶠ i in L, Continuous (s i)
  approx {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in L, ∀ z, |s i z - f z| ≤ ε

namespace Approx

variable {ι : Type} {L : Filter ι} {Z : Type} [TopologicalSpace Z]
variable {s : ι → Z → ℝ} {f : Z → ℝ}

lemma eval (h : Approx L s f) (z : Z) : Tendsto (fun i => s i z) L (𝓝 (f z)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [h.approx (half_pos he)] with _ b using (b z).trans_lt (half_lt_self he)

lemma expect (h : Approx L s f) (m : Mean Z) :
    Tendsto (fun i => m.expect (s i)) L (𝓝 (m.expect f)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [h.event,h.approx (half_pos he)] with i c b
  rw [Real.dist_eq,← m.expect_sub]
  exact (m.abs_le (c.sub h.continuous) b).trans_lt (half_lt_self he)

lemma rows {s : ι → G → ℝ} {f : G → ℝ} (h : Approx L s f) (X : UDual G) :
    Tendsto (fun i => row X (s i)) L (𝓝 (row X f)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  let δ := ε / (‖(1:X.Mat)‖ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h.event,h.approx hd] with i c b
  rw [dist_eq_norm,row,row,← Mean.cen_sub]
  simp only [← sub_smul]
  have cf := (c.sub h.continuous).smul (continuous_ρ X)
  refine ((Haar G).norm_cen_le cf).trans_lt (((Haar G).le cf.norm
    (c:=δ*‖(1:X.Mat)‖) fun g => ?_).trans_lt ?_)
  · change ‖(s i g - f g) • X.ρ g‖ ≤ _
    rw [norm_smul,norm_ρ]
    exact mul_le_mul_of_nonneg_right (b g) (norm_nonneg _)
  · calc
      _ < δ * (‖(1:X.Mat)‖ + 1) := by gcongr; simp
      _ = ε := div_mul_cancel₀ _ (by positivity)

end Approx

structure Bumps (a : D) (L : Filter (D → ℝ)) : Prop where
  test {U : Set D} (hu : U ∈ 𝓝 a) : ∀ᶠ f in L, NTest U f
  mass : ∀ᶠ f in L, (∫ x, f x ∂vol) = 1

omit [AtInfinity D] in
lemma Bumps.exists (a : D) : ∃ L, L.NeBot ∧ Bumps a L := by
  let I := {U : Set D // U ∈ 𝓝 a}
  have : Nonempty I := ⟨⟨univ,univ_mem⟩⟩
  have : IsCodirectedOrder I := ⟨fun x y => ⟨⟨_, inter_mem x.2 y.2⟩,inter_subset_left,inter_subset_right⟩⟩
  have b (i : I) : ∃ f, NTest i.1 f ∧ (∫ x, f x ∂vol) = 1 := by
    obtain ⟨U,s,o,h⟩ := mem_nhds_iff.mp i.2
    obtain ⟨f,test,-,e⟩ := NTest.cutoff o isCompact_singleton (singleton_subset_iff.mpr h)
    have p : 0 < ∫ x, f x ∂vol :=
      integral_pos_of_integrable_nonneg_nonzero test.continuous
        (test.continuous.integrable_of_hasCompactSupport test.compact)
        test.nonneg (show f a ≠ 0 by rw [e _ rfl]; simp)
    refine ⟨fun x => (∫ z, f z ∂vol)⁻¹ * f x,
      (test.mono s).mul_left continuous_const (fun _ => inv_nonneg.mpr p.le), ?_⟩
    rw [integral_const_mul,inv_mul_cancel₀ p.ne']
  choose f t m using b
  refine ⟨atBot.map f, inferInstance, ?_, eventually_map.mpr (.of_forall m)⟩
  intro U hu
  refine eventually_map.mpr ?_
  filter_upwards [eventually_le_atBot (⟨U,hu⟩ : I)] with i hi using (t i).mono hi

variable {a : D} {L : Filter (D → ℝ)}

omit [AtInfinity D] in
lemma Bumps.right (B : Bumps a L) {q} (hq : 0 < q) (ha : 1 < scale a * q) :
    ∀ᶠ f in L, Right 1 q f := by
  have o : IsOpen {x : D | 1 < scale x * q} :=
    isOpen_lt continuous_const (continuous_scale.mul continuous_const)
  filter_upwards [B.test (o.mem_nhds ha)] with f hf
  exact ⟨zero_lt_one,hq,hf.mono (fun _ hx => Or.inr (ne_of_lt hx)),fun _ hx => le_of_lt (hf.support hx)⟩

lemma Model.good (h : Model E F c d) : (F.kernel.twist c).Good E :=
  Good.twist_good ⟨h.presents,h.ordinary⟩ h.phase

omit [AtInfinity D] in
private lemma Bumps.loc {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (B : Bumps a L) {U : Set D} (o : IsOpen U) (ha : a ∈ U)
    {s : (D → ℝ) → Z → ℝ} (cs : ∀ f, NTest U f → Continuous (s f))
    {k : Z → D → ℝ} (ck : ∀ z x, x ∈ U → ContinuousAt (Function.uncurry k) (z,x))
    (eq : ∀ f, NTest U f → ∀ z, s f z = ∫ x, k z x * f x ∂vol) :
    Approx L s (fun z => k z a) := by
  have c : Continuous (fun z => k z a) :=
    continuous_iff_continuousAt.mpr fun z => (ck z a ha).tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const)
  have t := B.test (o.mem_nhds ha)
  refine ⟨c,t.mono cs,fun {ε} he => ?_⟩
  let S := {p : Z × D | |k p.1 p.2 - k p.1 a| < ε}
  have m : univ ×ˢ {a} ⊆ interior S := by
    rintro ⟨z,x⟩ ⟨-,h : x = a⟩
    subst x
    exact mem_interior_iff_mem_nhds.mpr (((ck z a ha).sub
      (c.comp continuous_fst).continuousAt).abs (gt_mem_nhds (by simpa using he)))
  obtain ⟨_,V,_,oV,s₁,s₂,v⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior m
  filter_upwards [t,B.mass,B.test (oV.mem_nhds (s₂ rfl))] with f hf mass hv z
  have i : Integrable f vol := hf.continuous.integrable_of_hasCompactSupport hf.compact
  have j : Integrable (fun x => k z x * f x) vol := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hf.hasCompactSupport.mul_left
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h : x ∈ tsupport f
    · exact ((ck z x (hf.support h)).comp (continuousAt_const.prodMk_nhds continuousAt_id)).mul
        hf.continuous.continuousAt
    refine (continuousAt_const (y:=0)).congr ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  rw [eq f hf z,show k z a = ∫ x, k z a * f x ∂vol by rw [integral_const_mul,mass,mul_one],
    ← integral_sub j (i.const_mul _), ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (i.const_mul ε) (.of_forall (fun x => ?_))) ?_
  · rw [← sub_mul,norm_mul, Real.norm_of_nonneg (hf.nonneg x)]
    by_cases h : f x = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (le_of_lt
      (interior_subset (s:=S) (a:=(z,x)) (v ⟨s₁ trivial,hv.mem h⟩))) (hf.nonneg x)
  · rw [integral_const_mul,mass,mul_one]

variable {q : ℝ}

lemma Model.localize {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (h : Model E F c d) (B : Bumps a L) (hq : 0 < q) (ha : a ∈ allowed 1 q)
    {x y : Z → G} (cx : Continuous x) (cy : Continuous y) :
    Approx L (fun f z => (F.kernel.twist c).score 1 q f (x z) (y z))
      (fun z => F.density 1 q (x z) (c (Real.log q) * y z) a) := by
  refine B.loc (isOpen_allowed ..) ha
    (fun f hf => h.good.cont zero_lt_one hq hf cx cy) ?_ ?_
  · intro z b hb
    exact F.continuous_density continuous_const continuous_const (cx.comp continuous_fst)
      (continuous_const.mul (cy.comp continuous_fst)) continuous_snd zero_lt_one hq hb
  · intro f hf z
    rw [score_twist,Real.log_one,h.phase.zero,one_mul,
      F.score zero_lt_one hq hf.toTestOn]

omit [AtInfinity D] in
lemma allowedAngle (l : kerTime D) {t} (ht : t ≠ 0) :
    (l:D) ∈ allowed 1 (Real.exp t) :=
  Or.inr (Ne.symm (by simpa [scale] using ht))

omit [IsTopologicalGroup G] [CompactSpace G] [AtInfinity D] in
lemma tap_gauge (F : RealField D G) (g x y : G) :
    F.tap (g*x) (g*y) = F.tap x y := by
  unfold RealField.tap
  rw [F.gauge]

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma angle_density {c : ℝ → G} (hc : Phase c) (l : kerTime D) (t) (x y) :
    F.density 1 (Real.exp t) x (c (Real.log (Real.exp t)) * y) l =
      ray F c l t (y⁻¹*x) := by
  rw [Real.log_exp,hc.central,RealField.density,one_mul,
    ← tap_gauge F y⁻¹, inv_mul_cancel_left]
  simp [ray,addr,RealField.offset]

variable {l : kerTime D} {t : ℝ}

lemma Model.angle {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (h : Model E F c d) (B : Bumps (l:D) L) (ht : t ≠ 0)
    {x y : Z → G} (cx : Continuous x) (cy : Continuous y) :
    Approx L (fun f z => (F.kernel.twist c).score 1 (Real.exp t) f (x z) (y z))
      (fun z => ray F c l t ((y z)⁻¹ * x z)) := by
  simpa only [angle_density h.phase] using h.localize B (Real.exp_pos _) (allowedAngle l ht) cx cy

lemma Model.angle_coeff (h : Model E F c d) (B : Bumps (l:D) L) (ht : t ≠ 0) (X) :
    Tendsto ((F.kernel.twist c).coeff X 1 (Real.exp t)) L (𝓝 (row X (ray F c l t))) := by
  simpa using! (h.angle B ht continuous_id (continuous_const (y:=1))).rows X

lemma Model.decay (h : Model E F c d) (X) {s} (hs : 0 < s) (ht : s ≤ t) :
    row X (ray F c l t) = Real.exp (-d X * (t-s)) • row X (ray F c l s) := by
  obtain ⟨_,_,B⟩ := Bumps.exists (l:D)
  refine tendsto_nhds_unique_of_eventuallyEq (h.angle_coeff B (hs.trans_le ht).ne' X)
    (tendsto_const_nhds.smul (h.angle_coeff B hs.ne' X)) ?_
  filter_upwards [B.right (Real.exp_pos s) (by simpa [scale] using hs)] with f hf
  simpa only [← Real.exp_add, sub_add_cancel] using h.radial.decay X hf (sub_nonneg.mpr ht)

lemma Model.wide (h : Model E F c d) (ht : 0 < t) (X) (ne : row X (ray F c l t) ≠ 0) :
    (F.kernel.twist c).Wide X := by
  obtain ⟨s,hts,hs⟩ : ∃ s, t ≤ s ∧ 8 < Real.exp s :=
    (eventually_ge_atTop t |>.and (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop 8))).exists
  have nz : row X (ray F c l s) ≠ 0 := by
    rw [h.decay X ht hts]
    exact smul_ne_zero (Real.exp_pos _).ne' ne
  let a := addr s l
  obtain ⟨L,_,B⟩ := Bumps.exists a
  have ha : 8 < scale a := by simpa [a,scale] using hs
  have ha' : 1 < scale a * 1 := by linarith
  have p : Approx L (fun f x => (F.kernel.twist c).score 1 1 f x 1) (fun x => F.tap x 1 a) := by
    simpa [h.phase.zero,RealField.density,RealField.offset] using
      h.localize B zero_lt_one (Or.inr ha'.ne) continuous_id (continuous_const (y:=1))
  have nr : row X (fun x => F.tap x 1 a) ≠ 0 := by
    intro e
    have eq : ray F c l s = fun x => F.tap ((c s)⁻¹ * x) 1 a := funext fun x => by
      rw [ray,← tap_gauge F (c s)⁻¹,inv_mul_cancel]
    apply nz
    rw [eq,(row_left X p.continuous _),e,mul_zero]
  suffices ∀ᶠ f in L, Right 1 1 f ∧ (∀ b ∈ tsupport f, 8 ≤ scale b) ∧
      (F.kernel.twist c).coeff X 1 1 f ≠ 0 from this.exists
  filter_upwards [B.right zero_lt_one ha', B.test (continuous_scale.continuousAt (le_mem_nhds ha)),
    (p.rows X).eventually (eventually_ne_nhds nr)] with f r hf ne
  exact ⟨r,fun _ hb => hf.support hb,ne⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
