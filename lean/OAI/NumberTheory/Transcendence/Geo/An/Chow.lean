module

public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec

import OAI.NumberTheory.Transcendence.Geo.An.ChowCuts

/-!
# Smooth Chow theorem

Apply cone results (`ChowExtend`, `ChowCuts`) to the punctured cone of
an embedded compact complex submanifold.
-/

noncomputable section

open Filter Topology Function AlgebraicGeometry AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.Analytic.Chow

variable {ι X : Type}

local notation "V" => ι → ℂ

def cone (f : X → CP ι) : Set V := {v | ∃ x, Rep (f x) v}

variable {f : X → CP ι}

def base (v : cone f) : X := v.property.choose

theorem rep (v : cone f) : Rep (f (base v)) v.val := v.property.choose_spec

theorem cone_ne (v : cone f) : v.val ≠ 0 := CP.rep_ne_zero (rep v)

variable [TopologicalSpace X] [Plots X]

variable (hf : HolEmbedding f)
include hf

theorem base_eq {v : cone f} {x : X} (h : Rep (f x) v.val) : base v = x :=
  hf.isEmbedding.injective ((rep v).unique h)

theorem hol_base (v : cone f) : HolAt base v :=
  hf.regAt_comp_iff.mp (CP.regAt_of_rep regAt_subtype_val (.of_forall rep))

variable [Fintype ι]

theorem hol_split (v : cone f) {i : ι} (hi : InChart (f (base v)) i) :
    HolIsoAt (fun w : cone f ↦ (base w, w.val i)) v := by
  classical
  let z := (base v, v.val i)
  let U (y : X × ℂ) := y.2 • normVec i (f y.1)
  have hy : HolAt (f ∘ Prod.fst) z := (hf.holAt _).comp regAt_fst
  have hu : HolAt U z :=
    regAt_snd.smul ((CP.regAt_normVec hi).comp (f := f ∘ Prod.fst) (x := z) hy)
  let g y : cone f := if h : U y ∈ cone f then ⟨_, h⟩ else v
  have ev : ∀ᶠ y in 𝓝 z, (g y).val = U y ∧ (base (g y), (g y).val i) = y := by
    have hn : z.2 ≠ 0 := ((rep v).inChart_iff.mp hi).ne_zero
    filter_upwards [hy.continuousAt.tendsto.eventually
      (CP.eventually_inChart hi), continuous_snd.continuousAt.eventually_ne hn] with y hy hn
    have hr : Rep (f y.1) (U y) := CP.rep_smul hy.rep hn
    have e : (g y).val = U y := by simp [g, show U y ∈ cone f from ⟨_, hr⟩]
    change InChart (f y.1) i at hy
    exact ⟨e, Prod.ext (base_eq hf (by rwa [e])) (by simp [e, U, hy.normVec_self])⟩
  have ha := (hol_base hf v).prodMk (regAt_subtype_val.apply i)
  refine ⟨ha, g, regAt_subtype.mpr (hu.congr (ev.mono fun _ h ↦ h.1.symm)), ?_, ev.mono fun _ h ↦ h.2⟩
  filter_upwards [ha.continuousAt.tendsto.eventually ev,
    ((hf.holAt _).comp (hol_base hf v)).continuousAt.tendsto.eventually
      (CP.eventually_inChart hi)] with w hw hi
  exact Subtype.ext (hw.1.trans ((rep w).smul_normVec hi))

theorem immersion (v : cone f) : HolImmersionAt Subtype.val v := by
  obtain ⟨i, hi⟩ := exists_inChart (f (base v))
  have hg := (hf.holImmersion _).prodMap HolImmersionAt.id |>.comp (x := v)
    (f := fun w ↦ (base w, w.val i))
    (hol_split hf v hi).holImmersionAt
  have : Nonempty ι := ⟨i⟩
  apply HolImmersionAt.of_comp ((CP.regAt_proj (cone_ne v)).prodMk (regAt_id.apply i))
    regAt_subtype_val
  exact hg.congr (.of_forall fun w ↦ Prod.ext (CP.proj_of_rep (rep w)).symm rfl)

theorem isCone [CManifold X] [CompactSpace X] : Cone (cone f) where
  manifold := ⟨fun v ↦ by
    obtain ⟨i, hi⟩ := exists_inChart (f (base v))
    exact ⟨_, (hol_split hf v hi).hasDim_iff.mpr (hasDim_cdim _)⟩⟩
  immersion := immersion hf
  ne_zero := cone_ne
  smul_mem v a ha := ⟨_, CP.rep_smul (rep v) ha⟩
  cocompact := by
    let B := Metric.sphere (0 : V) 1
    have hb (v : B) : Unimod v.val :=
      CP.unimod_iff_ne_zero.mpr fun e ↦ by simpa [B, e] using v.property
    let p (v : B) := ofVec _ (hb v)
    have hp : Continuous p := continuous_iff_continuousAt.mpr fun v ↦
      (CP.regAt_ofVec (k := .hol) regAt_subtype_val hb).continuousAt
    have : CompactSpace (p ⁻¹' Set.range f) :=
      isCompact_iff_compactSpace.mp ((isCompact_range hf.continuous).isClosed.preimage hp).isCompact
    let q (v : p ⁻¹' Set.range f) : cone f := ⟨v.val.val, by
      obtain ⟨x, e⟩ := v.property
      exact ⟨x, e.symm ▸ rep_ofVec ..⟩⟩
    refine ⟨_, isCompact_range (show Continuous q by unfold q; fun_prop), fun x ↦ ?_⟩
    obtain ⟨v, hv, e⟩ := CP.exists_rep_norm (f (base x)) zero_lt_one
    obtain ⟨a, ea⟩ := hv.exists_unit_smul (rep x)
    exact ⟨_, ⟨⟨⟨v, by simpa [B]⟩, _, hv.ofVec_eq.symm⟩, rfl⟩, a, a.ne_zero, ea.symm⟩

omit [Fintype ι] in
theorem section_on_cone {d} {s} (hs : CP.HolSection f d s) :
    (fun v ↦ s (base v) v.val) ∈ sections (cone f) d := by
  constructor
  · intro v
    obtain ⟨i, hi⟩ := exists_inChart (f (base v))
    let u (x) := normVec i (f x)
    have hg := (hf.holAt _).continuousAt.tendsto.eventually (CP.eventually_inChart hi)
    have hh := hs.hol (base v) u ((CP.regAt_normVec hi).comp (hf.holAt _))
      (hg.mono fun _ hx ↦ hx.rep)
    have he : HolAt (fun w : cone f ↦ (w.val i)^d * s (base w) (u (base w))) v :=
      ((regAt_subtype_val.apply i).pow d).mul (hh.comp (hol_base hf v))
    apply he.congr
    filter_upwards [(hol_base hf v).continuousAt.tendsto.eventually hg] with w hw
    have := hs.smul _ _ hw.rep (w.val i) ((rep w).inChart_iff.mp hw).ne_zero
    rw [(rep w).smul_normVec hw] at this
    exact this.symm
  · intro v w a ha e
    have eq : base w = base v := base_eq hf (by rw [e]; exact CP.rep_smul (rep v) ha)
    dsimp only
    rw [eq, e]
    exact hs.smul _ _ (rep v) _ ha

omit [Fintype ι] in
theorem extends_of {d} (he : Extends (cone f) d) : CP.Extends f d := by
  intro s hs
  obtain ⟨P, hp, ep⟩ := he ⟨_, section_on_cone hf hs⟩
  refine ⟨P, hp, fun x v hv ↦ ?_⟩
  let w : cone f := ⟨v, x, hv⟩
  rw [← show base w = x from base_eq hf hv]
  exact (ep w).symm

omit [TopologicalSpace X] [Plots X] [Fintype ι] hf in
theorem vanishes {d} {P} (hp : Equations (cone f) d P) : CP.Vanishes f P :=
  fun x v h ↦ hp.2 ⟨v, x, h⟩

theorem final [CompactSpace X] [CManifold X] :
    ∀ᶠ d in atTop, CP.Cuts f d ∧ CP.CutsTangent f d ∧ CP.Extends f d := by
  have h := isCone hf
  filter_upwards [h.cuts_high, h.extension_high] with d hd he
  refine ⟨?_, ?_, extends_of hf he⟩
  · intro y v hv hall
    obtain ⟨z, rfl, -⟩ := (hd v 0 (CP.rep_ne_zero hv)).mp
      (fun P hp ↦ ⟨hall P hp.1 (vanishes hp), map_zero _⟩)
    exact ⟨_, (rep z).unique hv⟩
  · intro x v hv w hall
    have line : HasDerivAt (fun t : ℂ ↦ v + t • w) w 0 := by
      have hd := (ContinuousLinearMap.toSpanSingleton ℂ w).hasFDerivAt (x := 0)
      exact hd.const_add v
    have test : Test (cone f) d v w := by
      intro P hp
      have dd : HasDerivAt (fun t : ℂ ↦ P.eval (v + t • w)) (diff P v w) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := fun z ↦ P.eval z) 0
          (by simpa using hasFDerivAt_eval P v) line
      exact ⟨vanishes hp x v hv, dd.unique (hall P hp.1 (vanishes hp))⟩
    obtain ⟨z, rfl, hw⟩ := (hd v w (CP.rep_ne_zero hv)).mp test
    obtain ⟨c, rfl, hc, dc⟩ := h.curve z hw
    refine ⟨base ∘ c, Subtype.val ∘ c, (hol_base hf _).comp hc, regAt_subtype.mp hc,
      base_eq hf hv, rfl, .of_forall fun _ ↦ rep _, fun i ↦ ?_⟩
    let p : (V) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact p.hasFDerivAt.comp_hasDerivAt _ dc

end OAI.NumberTheory.Transcendence.Analytic.Chow

namespace OAI.NumberTheory.Transcendence.Analytic

public theorem SmoothChow.assemblyStep : SmoothChow where
  chow := by
    intro ι X _ _ _ _ _ f hf
    cases nonempty_fintype ι
    exact Chow.final hf

end OAI.NumberTheory.Transcendence.Analytic
