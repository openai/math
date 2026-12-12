module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SubdivisionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.TriangleDoubles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.InteriorNet
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ClosedReflection

/-!
# Sampling and limit passage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
universe u

class Ground : Prop where
  tape {ι : Type} [Finite ι]
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} :
    M.Realizes g p → dist = tread p 1 → FieldRecovery.Tape S
  bound {ι : Type} [Finite ι] {g : Cloth ι} (hg : g.Smooth) :
    ∃ K ≥ (1:ℝ), g.Bounded K

lemma Pace.refine {ι S : Type} [MetricSpace S] {p : ι → ℂ → S} {s : ℝ}
    (hp : Pace p s) (n : ℕ) : Pace (loom p n) (s * MetricMesh.step n) := by
  obtain ⟨hs,r,hr,e⟩ := hp
  refine ⟨mul_pos hs (step_pos _),r / MetricMesh.step n,
    (one_le_div (step_pos _)).mpr ((step_le_one _).trans hr), fun x y => ?_⟩
  rw [mul_assoc, tread_loom, mul_div_cancel₀ _ (step_pos _).ne', e]
  exact div_nonneg (zero_le_one.trans hr) (step_pos _).le

abbrev Wind : Filter (ℝ × ℕ × ℕ) :=
  (𝓝[>] (0:ℝ)).curry (atTop.curry atTop)

class SamplingLimits : Prop where
  reap {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {K A : ℝ} (R : ℝ → Formula)
      (hR : ∀ᶠ c in 𝓝[>] (0:ℝ), Recipe K A c (R c))
      {g : Cloth Bool} (hg : Tuned K g) (b : Bool)
      {f : ℂ → X} {L} (hf : LipschitzOnWith L f patch) :
    Tendsto (fun w => pearl (R w.1) b g f w.2.1 w.2.2) Wind
      (𝓝 (energy (g false) f patch + energy (g true) f patch))

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
  {ι : Type} [Finite ι] {M N : Mesh ι} {g h : Cloth ι}
  {K A : ℝ} {R : ℝ → Formula} {f : ι → ℂ → X} {L : ℝ≥0}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : ι → ℂ → S} {F : S → X}
  [Charge.{u}] [MeshEnergyBounds]

private abbrev mill (R : ℝ → Formula) (M : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X)
    (w : ℝ × ℕ × ℕ) : ℝ :=
  twinDraw (R w.1) M g f w.2.1 w.2.2

private lemma harvest [Ground] [FieldRecovery.ExistenceOfSamples.{u}]
    (hR : ∀ᶠ c in 𝓝[>] (0:ℝ), Recipe K A c (R c))
    (hp : M.Realizes g p) (hg : Tuned K g)
    (hf : FaceLip L f) (hF : ∀ i, EqOn (F ∘ p i) (f i) patch) :
    (∀ᶠ w in Wind, 0 ≤ mill R M g f w) ∧
    Tendsto (fun w => ENNReal.ofReal (mill R M g f w)) Wind (𝓝 (cost F)) := by
  suffices H : ∀ W ∈ 𝓝 (cost F), ∀ᶠ w in Wind,
      0 ≤ mill R M g f w ∧ ENNReal.ofReal (mill R M g f w) ∈ W from
    ⟨(H _ univ_mem).mono (fun _ h => h.1), fun _ h => (H _ h).mono fun _ q => q.2⟩
  intro W hW
  let := hp.toPresents.metric zero_lt_one
  have := hp.toPresents.compact
  have d : dist = tread p 1 := rfl
  obtain ⟨_,lip⟩ := (exists_faceLip_iff (f := F) zero_lt_one d).mp ⟨_,hf.congr fun i => (hF i).symm⟩
  rw [eventually_curry_iff]
  filter_upwards [hR,(FieldRecovery.ExistenceOfSamples.sampling (Ground.tape hp d)).iter lip A W hW] with c recp H
  refine eventually_curry_iff.mpr (Eventually.of_forall fun m => ?_)
  have lim : Tendsto (fun n => 1 * MetricMesh.step n * MetricMesh.step m) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_step.mul_const (MetricMesh.step m),
      Eventually.of_forall fun _ => mul_pos (mul_pos zero_lt_one (step_pos _)) (step_pos _)⟩
  filter_upwards [lim.eventually H] with n hz
  have q := (hp.refine n).refine m
  have t := (hg.refine n).refine m
  obtain ⟨P,sits⟩ := (recp.pack _ t).brew q
  have legal := (rig q.toPresents recipe_width_pos sits).legal
  have tiny := recp.tiny ((M.refine n).refine m) t
  have stip := (((Pace.unit d).refine n).refine m).stipple q.toPresents recp.eight recp.small sits tiny
  dsimp only [mill, twinDraw, draw]
  rw [tariff_eq q sits, show (fun i => loom (loom f n) m i core) = sample P F from ?_]
  · exact ⟨(Charge.for_fee legal X).nonneg _, hz _ inferInstance _ (.inr stip)⟩
  · funext i
    rw [sample, (sits i).center, (tiny i).heart]
    exact (hF _ (i.1.2.mapsTo (i.2.mapsTo core_mem))).symm

variable [MeshCosts.ConformalMeshes] [Gluing.{u}] [SamplingLimits.{u}]

private lemma lim_sum (hR : ∀ᶠ c in 𝓝[>] (0:ℝ), Recipe K A c (R c))
    (hg : Tuned K g) (hh : Tuned K h) (hf : FaceLip L f)
    (hM : M.Closed) (hN : N.Closed) (eq : N.neg = M.rev.neg)
    (fm : M.Fits f) (fn : N.Fits f) :
    Tendsto (fun w => mill R M g f w + mill R N h f w) Wind
      (𝓝 (charge g f + charge h f)) := by
  let P (w : ℝ × ℕ × ℕ) :=
    ∑' i, pearl (R w.1) (M.neg i) (duo g h i) (f i) w.2.1 w.2.2
  have l : Tendsto P Wind (𝓝 (charge g f + charge h f)) := by
    cases nonempty_fintype ι
    simp only [P, charge, tsum_fintype, ← Finset.sum_add_distrib]
    refine tendsto_finsetSum _ (fun i _ => ?_)
    exact SamplingLimits.reap R hR (hg.duo hh i) _ (hf i)
  have d : Tendsto (fun w => mill R M g f w + mill R N h f w - P w) Wind (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
    filter_upwards [hR] with c recp
    obtain ⟨C,hC⟩ := flip (ι := ι) (X := X) recp
    have lim : Tendsto (fun m => C * (L:ℝ)^2 * MetricMesh.step m) atTop (𝓝 0) := by
      simpa using tendsto_step.const_mul (C * (L:ℝ)^2)
    refine eventually_curry_iff.mpr ?_
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with m hm
    refine Eventually.of_forall fun n => ?_
    rw [Real.dist_eq,sub_zero]
    exact (hC hg hh hf hM hN eq fm fn m n).trans_lt hm
  simpa using d.add l

variable [FieldRecovery.ExistenceOfSamples.{u}] [Ground] [FixedHoles] [CenterData]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] {q : ι → ℂ → T} {G : T → X}

private lemma opposite
    (hp : M.Realizes g p) (hq : N.Realizes h q) (hf : FaceLip L f)
    (hF : ∀ i, EqOn (F ∘ p i) (f i) patch)
    (hG : ∀ i, EqOn (G ∘ q i) (f i) patch)
    (eq : N.neg = M.rev.neg) :
    cost F ≠ ⊤ ∧
      (cost F).toReal + (cost G).toReal = charge g f + charge h f := by
  let D : Cloth (ι ⊕ ι) := Sum.elim g h
  have s : D.Smooth := by
    refine MeshCosts.smooth_iff.mpr ?_
    rintro (i|i)
    exacts [MeshCosts.smooth_iff.mp hp.smooth i, MeshCosts.smooth_iff.mp hq.smooth i]
  obtain ⟨k,hk,b⟩ := Ground.bound s
  have hg : Tuned k g := fun i => tuned s b (.inl i)
  have hh : Tuned k h := fun i => tuned s b (.inr i)
  obtain ⟨_,_,R,hR⟩ := recipes hk
  obtain ⟨z,lp⟩ := harvest hR hp hg hf hF
  obtain ⟨z',lq⟩ := harvest hR hq hh hf hG
  have l := lim_sum hR hg hh hf hp.closed hq.closed eq
    ((hp.toPresents.fits_comp F).congr hF)
    ((hq.toPresents.fits_comp G).congr hG)
  have nonneg : ∀ᶠ w in Wind, 0 ≤ mill R M g f w + mill R N h f w :=
    z.mp (z'.mono fun _ h₂ h₁ => add_nonneg h₁ h₂)
  have : Wind.NeBot := by
    refine ⟨fun e => ?_⟩
    have h : ∅ ∈ Wind := e.symm ▸ mem_bot
    obtain ⟨_,h⟩ := (mem_curry_iff.mp h).exists
    obtain ⟨_,h⟩ := (eventually_curry_iff.mp h).exists
    exact h.exists.choose_spec
  have nn := ge_of_tendsto l nonneg
  have e : cost F + cost G = ENNReal.ofReal (charge g f + charge h f) :=
    tendsto_nhds_unique (lp.add lq) ((ENNReal.tendsto_ofReal l).congr' (by
      filter_upwards [z,z'] with w h₁ h₂
      exact ENNReal.ofReal_add h₁ h₂))
  obtain ⟨a,b⟩ := ENNReal.add_ne_top.mp (e.trans_ne ENNReal.ofReal_ne_top)
  exact ⟨a, by rw [← ENNReal.toReal_add a b,e,ENNReal.toReal_ofReal nn]⟩

private lemma all_angles
    (hp : M.Realizes g p) (hq : N.Realizes h q) (hf : FaceLip L f)
    (hF : ∀ i, EqOn (F ∘ p i) (f i) patch)
    (hG : ∀ i, EqOn (G ∘ q i) (f i) patch) :
    cost F ≠ ⊤ ∧
      (N.neg = M.neg → (cost F).toReal - charge g f = (cost G).toReal - charge h f) := by
  obtain ⟨_,_,_,_,_,hr,_,hH⟩ := MeshCosts.ConformalMeshes.house hp.closed.rev hp.smooth
    ((hp.toPresents.fits_comp F).congr hF).rev
  obtain ⟨a,b⟩ := opposite hp hr hf hF hH rfl
  refine ⟨a,fun e => ?_⟩
  have eq : M.rev.neg = N.rev.neg := by ext; simp only [Mesh.rev_neg,e]
  have c := (opposite hq hr hf hG hH eq).2
  linarith

theorem Principle.of_prerequisites : Principle.{u} where
  law hp hq hf hF hG := by
    obtain ⟨a,b⟩ := all_angles hp hq hf hF hG
    have a' := (all_angles hq hp hf hG hF).1
    have c e := (opposite hp hq hf hF hG e).2
    refine ⟨a,a',c,fun e => by linarith [c e], b, fun e d => ?_⟩
    exact (ENNReal.toReal_eq_toReal_iff' a a').mp (by linarith [b e])

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
