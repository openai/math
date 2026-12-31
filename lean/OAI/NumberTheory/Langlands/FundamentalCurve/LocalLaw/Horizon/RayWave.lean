module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Localize

/-!
# Rays are waves. Mixed peaks.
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

variable {l : kerTime D} {t : ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ray_pos (ht : t ≠ 0) (g : G) : 0 < ray F c l t g :=
  inv_pos.mpr (pow_pos (F.cost_pos _ _ (by simpa [off] using ht)) _)

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma continuous_ray {Z : Type} [TopologicalSpace Z] {l : Z → kerTime D} {t : Z → ℝ}
    {g : Z → G} (cc : Continuous c) (cl : Continuous l) (ct : Continuous t)
    (cg : Continuous g) {z : Z} (nt : t z ≠ 0) :
    ContinuousAt (fun z => ray F c (l z) (t z) (g z)) z :=
  let ca := continuous_addr.comp (ct.prodMk cl)
  (F.continuous_tap (g z) (c (t z)) (u:=addr (t z) (l z))
      (by simpa [off] using nt)).tendsto.comp
    ((cg.prodMk ((cc.comp ct).prodMk ca)).tendsto _)

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma continuous_ray_angle (ht : t ≠ 0) :
    Continuous (fun p : kerTime D × G => ray F c p.1 t p.2) :=
  continuous_iff_continuousAt.mpr fun (l,g) =>
    (F.continuous_tap g (c t) (u:=addr t l) (by simpa [off] using ht)).tendsto.comp
      ((continuous_snd.prodMk (continuous_const.prodMk
        (continuous_addr.comp (continuous_const.prodMk continuous_fst)))).tendsto (l,g))

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma continuous_ray_right (ht : t ≠ 0) : Continuous (ray F c l t) :=
  (continuous_ray_angle ht).comp (continuous_const.prodMk continuous_id)

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ray_far (F : RealField D G) (c : ℝ → G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ l g, |ray F c l t g - 1| ≤ ε := by
  have c₁ : ContinuousAt (fun x : ℝ => |(x^F.n)⁻¹-1|) 1 := by fun_prop (disch:=simp)
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp
    (c₁.preimage_mem_nhds (ge_mem_nhds (a:=ε) (by simpa using he)))
  have t := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.atBot_div_const (by exact_mod_cast F.pos : 0 < (F.n:ℝ)))
  filter_upwards [t.eventually (gt_mem_nhds hd)] with t (ht : Real.exp (-t / F.n) < δ) l g
  apply h (a:=F.cost g (c t) (addr t l))
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  have a := F.upper g (c t) (addr t l)
  have b := (le_abs_self _).trans (F.lower g (c t) (addr t l))
  rw [time_addr] at a b
  constructor <;> linarith

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ray_fixed (a : G) (ha : a ∈ aliasSet F) (g : G) :
    ray F c l t (g*a) = ray F c l t g := by
  have ag : F.cost (g*a) g 1 = 0 := by
    simpa [show F.cost a 1 1 = 0 from ha] using congrFun (F.gauge g a 1) 1
  unfold ray RealField.tap
  rw [((F.eq_iff zero_lt_one zero_lt_one ..).mp
    ((F.alias_iff ..).mpr ag _ _ zero_lt_one zero_lt_one _))]

lemma Model.wave (h : Model E F c d) (l : kerTime D) :
    Wave (F.kernel.twist c).Wide d (aliasSet F) (ray F c l) where
  continuous ht := continuous_ray_right ht.ne'
  decay X _ _ hs ht := h.decay X hs ht
  safe ht := ⟨continuous_ray_right ht.ne',h.wide ht,ray_fixed⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ray_zero_limit (F : RealField D G) (hc : Phase c) (g) :
    Tendsto (fun t => (ray F c 1 t g)⁻¹) (𝓝[>] 0) (𝓝 ((F.cost g 1 1)^F.n)) := by
  simp only [ray,RealField.tap,addr_one,inv_inv]
  simpa only [hc.zero,shift_zero,Function.comp_def] using
    ((((F.continuous.comp ((continuous_const (y:=g)).prodMk
      (hc.continuous.prodMk continuous_shift)))).tendsto 0).pow F.n).mono_left nhdsWithin_le_nhds

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ray_blow (F : RealField D G) (hc : Phase c) :
    Tendsto (fun t => ray F c 1 t 1) (𝓝[>] 0) atTop := by
  have lim := ray_zero_limit F hc 1
  rw [F.zero, zero_pow F.pos.ne'] at lim
  have t := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨lim, Eventually.mono self_mem_nhdsWithin (fun _ (h : 0 < _) => inv_pos.mpr (ray_pos h.ne' _))⟩)
  simpa only [Function.comp_def,inv_inv] using t

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ray_flat (hc : Phase c) {g} (hg : g ∉ aliasSet F) :
    Tendsto (fun t => ray F c 1 t g) (𝓝[>] 0) (𝓝 (((F.cost g 1 1)^F.n)⁻¹)) := by
  simpa using (ray_zero_limit F hc g).inv₀ (pow_ne_zero _ hg)

lemma Model.peak [T2Space G] [RowPW G] (engine : Engine) (h : Model E F c d) :
    Peak (F.kernel.twist c).Wide d (aliasSet F) where
  nonneg := h.radial.nonneg
  gear := engine _ E _ h.good.toPresents h.ordinary h.adaptive
    (Good.twist_recovery ⟨h.presents,h.ordinary⟩ h.phase
      (F.recovery (by simp) (by simp))) h.radial
  mixed g k hg hk := by
    have flat := (ray_flat h.phase hg).add (ray_flat h.phase hk)
    have blow := ray_blow F h.phase
    obtain ⟨C,hC⟩ := exists_gt (((F.cost g 1 1)^F.n)⁻¹ + ((F.cost k 1 1)^F.n)⁻¹)
    obtain ⟨t,⟨t₁,t₂⟩,ht⟩ := (((flat.eventually (gt_mem_nhds hC)).and
      (blow.eventually (eventually_gt_atTop C))).and self_mem_nhdsWithin).exists
    refine ⟨_,(h.wave 1).safe ht,Ne.symm ((t₁.trans t₂).trans ?_).ne⟩
    exact lt_add_of_pos_left _ (ray_pos (ne_of_gt ht) _)
  moving := by
    have blow := ray_blow F h.phase
    obtain ⟨s,st,b⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one : Ioo 0 1 ∈ 𝓝[>] (0:ℝ))
      (blow.eventually (eventually_gt_atTop (ray F c 1 1 1)))).exists
    refine ⟨_,(h.wave 1).safe st.1,?_⟩
    by_contra! z
    have e : ray F c 1 1 = ray F c 1 s := by
      refine RowPW.ext (continuous_ray_right one_ne_zero)
        (continuous_ray_right st.1.ne') (fun X => ?_)
      rw [h.decay X st.1 st.2.le]
      by_cases n : row X (ray F c 1 s) = 0
      · rw [n,smul_zero]
      simp [(z X n).antisymm (h.radial.nonneg X)]
    exact b.ne (congrFun e _)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
