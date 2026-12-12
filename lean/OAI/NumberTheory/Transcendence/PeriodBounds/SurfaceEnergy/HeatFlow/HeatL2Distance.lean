module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds

/-!
# Facts about square fields
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {T : Type} [TopologicalSpace T]
  {X : Type u} [MetricSpace X]
  {p : T → S} {g : ConformalMetric S} {ρ : deck p →* (X ≃ᵢ X)} {f h a : T → X}

structure Visible (g : ConformalMetric S) (ρ : deck p →* (X ≃ᵢ X)) (f : T → X) : Prop where
  eqv : Equivariant ρ f
  patch (s : Set S) (hs : IsOpen s) (c : S → T) (hc : ContinuousOn c s)
    (hl : ∀ x ∈ s, p (c x) = x) :
    AEStronglyMeasurable (f ∘ c) (g.area.restrict s)

lemma Square.visible (hf : Square g ρ f) : Visible g ρ f := ⟨hf.eqv,hf.patch⟩

variable [IsSurface S] [BorelSpace S]

lemma visible_of_continuous (he : Equivariant ρ f) (hf : Continuous f) :
    Visible g ρ f where
  eqv := he
  patch _ hs _ hc _ := (hf.comp_continuousOn hc).aestronglyMeasurable hs.measurableSet

lemma adm_square (hp : Continuous p) (hf : Admissible g ρ f) : Square g ρ f where
  eqv := hf.eqv
  patch := (visible_of_continuous hf.eqv (g := g) (hf.continuous hp)).patch
  reference := ⟨f,hf,by simp [gap_self]⟩

lemma Visible.gap_meas (hp : Reg p) (hf : Visible g ρ f) (hh : Visible g ρ h) :
    AEStronglyMeasurable (gap p f h) g.area := by
  have key (x : S) : ∃ s ∈ 𝓝 x, AEStronglyMeasurable (gap p f h) (g.area.restrict s) := by
    obtain ⟨x,rfl⟩ := hp.surj x
    obtain ⟨e,hx,rfl⟩ := hp.cover.isLocalHomeomorph x
    have s := e.open_target
    refine ⟨_, s.mem_nhds (e.map_source hx),
      ((hf.patch _ s _ e.continuousOn_symm (fun _ => e.right_inv)).dist
       (hh.patch _ s _ e.continuousOn_symm (fun _ => e.right_inv))).congr ?_⟩
    filter_upwards [ae_restrict_mem s.measurableSet] with y hy
    simpa only [e.right_inv hy, Function.comp_apply] using (gap_apply hp hf.eqv hh.eqv (e.symm y)).symm
  choose s hs h using key
  obtain ⟨t,ht,he⟩ := TopologicalSpace.countable_cover_nhds hs
  have := ht.to_subtype
  rw [← Measure.restrict_univ (μ := g.area), ← he, biUnion_eq_iUnion]
  exact .iUnion fun _ => h _

lemma Visible.gap_mem (hp : Reg p) (hf : Visible g ρ f) (hh : Visible g ρ h)
    (hi : Integrable (fun x => gap p f h x ^ 2) g.area) :
    MemLp (gap p f h) 2 g.area :=
  (memLp_two_iff_integrable_sq (hf.gap_meas hp hh)).mpr hi

lemma Visible.gap_dom (hp : Reg p) (hf : Visible g ρ f) (hh : Visible g ρ h)
    {q : S → ℝ} (hi : MemLp q 2 g.area) (hd : ∀ x, gap p f h x ≤ q x) :
    MemLp (gap p f h) 2 g.area :=
  hi.mono (hf.gap_meas hp hh) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (gap_nonneg _ _ _ _), Real.norm_eq_abs]
    exact (hd x).trans (le_abs_self _))

lemma Visible.gap_trans (hp : Reg p) (hf : Visible g ρ f) (hh : Visible g ρ h)
    (h₁ : MemLp (gap p f a) 2 g.area) (h₂ : MemLp (gap p a h) 2 g.area) :
    MemLp (gap p f h) 2 g.area :=
  hf.gap_dom hp hh (h₁.add h₂) (gap_triangle _ _ _ _)

lemma Visible.square (hp : Reg p) (hf : Visible g ρ f) (hh : Square g ρ h)
    (h₁ : MemLp (gap p f h) 2 g.area) : Square g ρ f := by
  obtain ⟨a,ha,i⟩ := hh.reference
  have v := (adm_square hp.cover.continuous ha).visible
  exact ⟨hf.eqv,hf.patch,a,ha,(hf.gap_trans hp v h₁ (hh.visible.gap_mem hp v i)).integrable_sq⟩

section Mix

variable [Space X]

omit [IsSurface S] [BorelSpace S] [MeasurableSpace S]
    [ChartedSpace ℂ S] [TopologicalSpace S] in
lemma mix_eqv (hf : Equivariant ρ f) (hh : Equivariant ρ h) (t : I) :
    Equivariant ρ (fun x => chord (f x) (h x) t) := by
  intro γ x
  dsimp only
  rw [hf, hh, (ρ γ).isometry.map_chord]

omit [IsSurface S] [BorelSpace S] in
lemma Visible.mix (hf : Visible g ρ f) (hh : Visible g ρ h) (t : I) :
    Visible g ρ (fun x => chord (f x) (h x) t) where
  eqv := mix_eqv hf.eqv hh.eqv t
  patch s hs c hc hl := by
    have ct : Continuous (fun x : X × X => chord x.1 x.2 t) :=
      continuous_chord continuous_fst continuous_snd continuous_const
    have v := ct.comp_aestronglyMeasurable
      ((hf.patch s hs c hc hl).prodMk (hh.patch s hs c hc hl))
    simpa only [Function.comp_def] using v

omit [BorelSpace S] [MeasurableSpace S] in
lemma adm_mix (hp : Reg p) (hf : Admissible g ρ f) (hh : Admissible g ρ h) (t : I) :
    Admissible g ρ (fun x => chord (f x) (h x) t) := by
  obtain ⟨r,a,b⟩ := hf.common hh hp
  refine ⟨mix_eqv hf.eqv hh.eqv t, r, (a.pair b).nonexp (F := fun x => chord x.1 x.2 t) ?_⟩
  intro x y
  refine (dist_chord_le ..).trans ?_
  rw [Prod.dist_eq]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) t.2.1)).trans (by rw [← add_mul]; simp)

end Mix

variable [ChartedSpace ℂ T] [IsSurface T] [Window.{u}]

lemma Square.gap_mem (hc : Coast g p) (hf : Square g ρ f) (hh : Square g ρ h) :
    MemLp (gap p f h) 2 g.area := by
  obtain ⟨a,ha,hfa⟩ := hf.reference
  obtain ⟨b,hb,hhb⟩ := hh.reference
  have va := (adm_square hc.reg.cover.continuous ha).visible
  have vb := (adm_square hc.reg.cover.continuous hb).visible
  exact hf.visible.gap_trans hc.reg hh.visible (hf.visible.gap_mem hc.reg va hfa)
    (va.gap_trans hc.reg hh.visible
      (va.gap_mem hc.reg vb (Window.integrable hc ha hb))
      (by rw [gap_comm]; exact hh.visible.gap_mem hc.reg vb hhb))

lemma Square.gap_int (hc : Coast g p) (hf : Square g ρ f) (hh : Square g ρ h) :
    Integrable (fun x => gap p f h x ^ 2) g.area :=
  (hf.gap_mem hc hh).integrable_sq

lemma d₂_eq_zero (hc : Coast g p) (hf : Square g ρ f) (hh : Square g ρ h) :
    d₂ g p f h = 0 ↔ ∀ᵐ x ∂g.area, ∀ y, p y = x → f y = h y := by
  rw [← sq_eq_zero_iff, d₂_sq,
    integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hf.gap_int hc hh)]
  refine eventually_congr (.of_forall fun x => ?_)
  change gap p f h x ^ 2 = 0 ↔ _
  rw [sq_eq_zero_iff]
  have he y : gap p f h (p y) = 0 ↔ f y = h y := by
    rw [gap_apply hc.reg hf.eqv hh.eqv, dist_eq_zero]
  constructor
  · rintro h y rfl
    exact (he y).mp h
  · obtain ⟨y,rfl⟩ := hc.reg.surj x
    exact fun h => (he y).mpr (h y rfl)

lemma Square.mix [Space X] (hc : Coast g p) (hf : Square g ρ f) (hh : Square g ρ h) (t : I) :
    Square g ρ (fun x => chord (f x) (h x) t) := by
  have v := hf.visible.mix hh.visible t
  refine v.square hc.reg hf (v.gap_dom hc.reg hf.visible (hf.gap_mem hc hh) fun x => ?_)
  obtain ⟨y,rfl⟩ := hc.reg.surj x
  rw [gap_apply hc.reg v.eqv hf.eqv, gap_apply hc.reg hf.eqv hh.eqv, dist_chord_left]
  exact mul_le_of_le_one_left dist_nonneg t.2.2

lemma gap_norm (hc : Coast g p) (hf : Square g ρ f) (hh : Square g ρ h) :
    eLpNorm (gap p f h) 2 g.area = ENNReal.ofReal (d₂ g p f h) := by
  rw [(hf.gap_mem hc hh).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [d₂, Real.sqrt_eq_rpow]

lemma d₂_triangle (hc : Coast g p) (hf : Square g ρ f) (ha : Square g ρ a)
    (hh : Square g ρ h) : d₂ g p f h ≤ d₂ g p f a + d₂ g p a h := by
  have i := d₂_nonneg g p f a
  have j := d₂_nonneg g p a h
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg i j), ENNReal.ofReal_add i j,
    ← gap_norm hc hf ha, ← gap_norm hc ha hh, ← gap_norm hc hf hh]
  refine le_trans (eLpNorm_mono_real (hf.gap_mem hc hh).aestronglyMeasurable fun x => ?_)
    (eLpNorm_add_le (by norm_num))
  rw [Real.norm_of_nonneg (gap_nonneg ..)]
  exact gap_triangle _ _ _ _ _

lemma cn_field [Space X] (hc : Coast g p) (hf : Square g ρ f)
    (hh : Square g ρ h) (t : I) (ha : Square g ρ a) :
    d₂ g p a (fun x => chord (f x) (h x) t) ^ 2 ≤
      (1 - (t : ℝ)) * d₂ g p a f ^ 2 + t * d₂ g p a h ^ 2 -
      (1 - (t : ℝ)) * t * d₂ g p f h ^ 2 := by
  have b := hf.mix hc hh t
  have i := (ha.gap_int hc hf).const_mul (1 - (t : ℝ))
  have j := (ha.gap_int hc hh).const_mul (t : ℝ)
  have k := (hf.gap_int hc hh).const_mul ((1 - (t : ℝ)) * t)
  simp only [d₂_sq, ← integral_const_mul]
  rw [← integral_add' i j, ← integral_sub (i.add j) k]
  refine integral_mono (ha.gap_int hc b) ((i.add j).sub k) ?_
  intro x
  obtain ⟨y,rfl⟩ := hc.reg.surj x
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [gap_apply hc.reg ha.eqv b.eqv, gap_apply hc.reg ha.eqv hf.eqv,
    gap_apply hc.reg ha.eqv hh.eqv, gap_apply hc.reg hf.eqv hh.eqv]
  exact cn _ _ _ _

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
