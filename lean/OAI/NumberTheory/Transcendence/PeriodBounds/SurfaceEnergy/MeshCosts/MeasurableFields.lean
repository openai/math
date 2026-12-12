module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FieldDistance
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields

/-!
# EvaluationDiagram calculus

Copied and adapted from Heat.SquareFacts, with no gown needed,
allowing disconnected domain as well.
Consolidated: `Tuning`, for general reference-field predicates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal
open Filter
open scoped Topology ENNReal unitInterval
open Heat (gap gap_self gap_nonneg gap_comm gap_triangle)

universe u
variable
  {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {T : Type} [TopologicalSpace T]
  {X : Type u} [MetricSpace X]
  {p : T → S} {μ : Measure S} {ρ : deck p →* (X ≃ᵢ X)} {f h a : T → X}

lemma EvaluationDiagram.visible (hf : EvaluationDiagram μ ρ f) : Heard μ ρ f := hf.toHeard

variable [SecondCountableTopology S] [BorelSpace S]

lemma Moving.song (hf : Moving ρ f) : EvaluationDiagram μ ρ f where
  eqv := hf.1
  patch _ hs _ hc _ := (hf.2.comp_continuousOn hc).aestronglyMeasurable hs.measurableSet
  reference := ⟨f,hf,by simp [gap_self]⟩

lemma Heard.gap_meas (hp : Curtain p) (hf : Heard μ ρ f) (hh : Heard μ ρ h) :
    AEStronglyMeasurable (gap p f h) μ := by
  have key (x : S) : ∃ s ∈ 𝓝 x, AEStronglyMeasurable (gap p f h) (μ.restrict s) := by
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
  rw [← Measure.restrict_univ (μ := μ), ← he, biUnion_eq_iUnion]
  exact .iUnion fun _ => h _

lemma Heard.gap_mem (hp : Curtain p) (hf : Heard μ ρ f) (hh : Heard μ ρ h)
    (hi : Integrable (fun x => gap p f h x ^ 2) μ) :
    MemLp (gap p f h) 2 μ :=
  (memLp_two_iff_integrable_sq (hf.gap_meas hp hh)).mpr hi

lemma Heard.gap_dom (hp : Curtain p) (hf : Heard μ ρ f) (hh : Heard μ ρ h)
    {q : S → ℝ} (hi : MemLp q 2 μ) (hd : ∀ x, gap p f h x ≤ q x) :
    MemLp (gap p f h) 2 μ :=
  hi.mono (hf.gap_meas hp hh) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (gap_nonneg _ _ _ _), Real.norm_eq_abs]
    exact (hd x).trans (le_abs_self _))

lemma Heard.gap_trans (hp : Curtain p) (hf : Heard μ ρ f) (hh : Heard μ ρ h)
    (h₁ : MemLp (gap p f a) 2 μ) (h₂ : MemLp (gap p a h) 2 μ) :
    MemLp (gap p f h) 2 μ :=
  hf.gap_dom hp hh (h₁.add h₂) (gap_triangle _ _ _ _)

structure Tuning (μ : Measure S) (ρ : deck p →* (X ≃ᵢ X)) (P : (T → X) → Prop) : Prop where
  curtain : Curtain p
  hear ⦃f : T → X⦄ : P f → Heard μ ρ f
  mem ⦃f h : T → X⦄ : P f → P h → MemLp (gap p f h) 2 μ
  near ⦃f h : T → X⦄ : Heard μ ρ f → P h → MemLp (gap p f h) 2 μ → P f

variable {P : (T → X) → Prop}

lemma Tuning.of_reference (A : (T → X) → Prop) (hc : Curtain p)
    (aud : ∀ ⦃f⦄, A f → Heard μ ρ f)
    (int : ∀ ⦃f h⦄, A f → A h → Integrable (fun x => gap p f h x ^ 2) μ)
    (spec : ∀ f, P f ↔ Heard μ ρ f ∧ ∃ a, A a ∧ Integrable (fun x => gap p f a x ^ 2) μ) :
    Tuning μ ρ P where
  curtain := hc
  hear f hf := ((spec f).mp hf).1
  mem f h hf hh := by
    obtain ⟨vf,a,ha,hfa⟩ := (spec f).mp hf
    obtain ⟨vh,b,hb,hhb⟩ := (spec h).mp hh
    have va := aud ha
    have vb := aud hb
    exact vf.gap_trans hc vh (vf.gap_mem hc va hfa)
      (va.gap_trans hc vh (va.gap_mem hc vb (int ha hb)) (by rw [gap_comm]; exact vh.gap_mem hc vb hhb))
  near f h vf hh hi := by
    obtain ⟨vh,a,ha,i⟩ := (spec h).mp hh
    exact (spec f).mpr ⟨vf,a,ha,(vf.gap_trans hc (aud ha) hi (vh.gap_mem hc (aud ha) i)).integrable_sq⟩

section Mix

variable [Space X]

omit [SecondCountableTopology S] [BorelSpace S] in
lemma Heard.mix (hf : Heard μ ρ f) (hh : Heard μ ρ h) (t : I) :
    Heard μ ρ (fun x => chord (f x) (h x) t) where
  eqv := CoverCosts.chordEquivariant hf.eqv hh.eqv t
  patch s hs c hc hl := by
    have ct : Continuous (fun x : X × X => chord x.1 x.2 t) :=
      continuous_chord continuous_fst continuous_snd continuous_const
    have v := ct.comp_aestronglyMeasurable
      ((hf.patch s hs c hc hl).prodMk (hh.patch s hs c hc hl))
    simpa only [Function.comp_def] using v

end Mix

section EvaluationDiagram

variable [CompactSpace S] [IsFiniteMeasure μ]

omit [SecondCountableTopology S] in
lemma Moving.gap_int (hp : Curtain p) (hf : Moving ρ f) (hh : Moving ρ h) :
    Integrable (fun x => gap p f h x ^ 2) μ :=
  ((gap_continuous hp hf.1 hh.1 hf.2 hh.2).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma tune_song (hc : Curtain p) : Tuning μ ρ (EvaluationDiagram μ ρ) :=
  .of_reference (Moving ρ) hc
    (fun _ h => h.song.visible)
    (fun _ _ => Moving.gap_int hc)
    (fun _ => ⟨fun h => ⟨h.visible,h.reference⟩, fun h => ⟨h.1,h.2⟩⟩)

end EvaluationDiagram

namespace Tuning

variable (τ : Tuning μ ρ P)
include τ

omit [SecondCountableTopology S] [BorelSpace S] in
lemma gap_int (hf : P f) (hh : P h) :
    Integrable (fun x => gap p f h x ^ 2) μ :=
  (τ.mem hf hh).integrable_sq

omit [SecondCountableTopology S] [BorelSpace S] in
lemma d₂_eq_zero (hf : P f) (hh : P h) :
    d₂ μ p f h = 0 ↔ ∀ᵐ x ∂μ, ∀ y, p y = x → f y = h y := by
  rw [← sq_eq_zero_iff, d₂_sq,
    integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (τ.gap_int hf hh)]
  refine eventually_congr (.of_forall fun x => ?_)
  change gap p f h x ^ 2 = 0 ↔ _
  rw [sq_eq_zero_iff]
  have he y : gap p f h (p y) = 0 ↔ f y = h y := by
    rw [gap_apply τ.curtain (τ.hear hf).eqv (τ.hear hh).eqv, dist_eq_zero]
  constructor
  · rintro h y rfl
    exact (he y).mp h
  · obtain ⟨y,rfl⟩ := τ.curtain.surj x
    exact fun h => (he y).mpr (h y rfl)

lemma mix [Space X] (hf : P f) (hh : P h) (t : I) :
    P (fun x => chord (f x) (h x) t) := by
  have v := (τ.hear hf).mix (τ.hear hh) t
  refine τ.near v hf (v.gap_dom τ.curtain (τ.hear hf) (τ.mem hf hh) fun x => ?_)
  obtain ⟨y,rfl⟩ := τ.curtain.surj x
  rw [gap_apply τ.curtain v.eqv (τ.hear hf).eqv,
    gap_apply τ.curtain (τ.hear hf).eqv (τ.hear hh).eqv, dist_chord_left]
  exact mul_le_of_le_one_left dist_nonneg t.2.2

omit [SecondCountableTopology S] [BorelSpace S] in
lemma gap_norm (hf : P f) (hh : P h) :
    eLpNorm (gap p f h) 2 μ = ENNReal.ofReal (d₂ μ p f h) := by
  rw [(τ.mem hf hh).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [d₂, Real.sqrt_eq_rpow]

omit [SecondCountableTopology S] [BorelSpace S] in
lemma d₂_triangle (hf : P f) (ha : P a)
    (hh : P h) : d₂ μ p f h ≤ d₂ μ p f a + d₂ μ p a h := by
  have i := d₂_nonneg μ p f a
  have j := d₂_nonneg μ p a h
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg i j), ENNReal.ofReal_add i j,
    ← τ.gap_norm hf ha, ← τ.gap_norm ha hh, ← τ.gap_norm hf hh]
  refine le_trans (eLpNorm_mono_real (τ.mem hf hh).aestronglyMeasurable fun x => ?_)
    (eLpNorm_add_le (by norm_num))
  rw [Real.norm_of_nonneg (gap_nonneg ..)]
  exact gap_triangle _ _ _ _ _

lemma cn_field [Space X] (hf : P f)
    (hh : P h) (t : I) (ha : P a) :
    d₂ μ p a (fun x => chord (f x) (h x) t) ^ 2 ≤
      (1 - (t : ℝ)) * d₂ μ p a f ^ 2 + t * d₂ μ p a h ^ 2 -
      (1 - (t : ℝ)) * t * d₂ μ p f h ^ 2 := by
  have b := τ.mix hf hh t
  have i := (τ.gap_int ha hf).const_mul (1 - (t : ℝ))
  have j := (τ.gap_int ha hh).const_mul (t : ℝ)
  have k := (τ.gap_int hf hh).const_mul ((1 - (t : ℝ)) * t)
  simp only [d₂_sq, ← integral_const_mul]
  rw [← integral_add' i j, ← integral_sub (i.add j) k]
  refine integral_mono (τ.gap_int ha b) ((i.add j).sub k) ?_
  intro x
  obtain ⟨y,rfl⟩ := τ.curtain.surj x
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [gap_apply τ.curtain (τ.hear ha).eqv (τ.hear b).eqv,
    gap_apply τ.curtain (τ.hear ha).eqv (τ.hear hf).eqv,
    gap_apply τ.curtain (τ.hear ha).eqv (τ.hear hh).eqv,
    gap_apply τ.curtain (τ.hear hf).eqv (τ.hear hh).eqv]
  exact cn _ _ _ _

end Tuning

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
