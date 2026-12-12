module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCoordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Graphs
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ParametrizationSpec
public import OAI.Analysis.Nash.Theory

import OAI.Analysis.Nash.PolynomialEvaluation

/-!
# Nash maps on algebraic loci

A Nash germ on an algebraic locus is determined by its value at the base
point. Nash maps therefore send germs of loci into germs at their values,
including loci over fields of parameters.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Set Topology OAI.Analysis.Nash Fields IntermediateField

variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}

section

variable [Parametrization] [NashTheory]

theorem eventuallyEq_on_algLocus_of_nashAt {f g : (I → ℂ) → ℂ} (hf : NashAt x f) (hg : NashAt x g)
    (e : f x = g x) :
    ∀ᶠ v in 𝓝[algLocus qbar x] x, f v = g v := by
  obtain ⟨B, _, π, p, hp⟩ := Parametrization.exists_param x
  have c : Tendsto (fun v => v ∘ π) (𝓝 x) (𝓝 (x ∘ π)) :=
    tendsto_pi_nhds.mpr fun _ => (continuous_apply _).tendsto _
  have eh := (hf.comp_of_eq hp.nash hp.base).eventuallyEq_of_eq
    (hg.comp_of_eq hp.nash hp.base) hp.ai (by rw [hp.base, e])
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hp.right, c.eventually eh] with v right pp hv
  rwa [← right (algLocus_anti bot_le hv)]

theorem tendsto_algLocus_qbar_of_nashAt {f : (I → ℂ) → J → ℂ} (hf : NashAt x f) :
    Tendsto f (𝓝[algLocus qbar x] x) (𝓝[algLocus qbar (f x)] (f x)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨hf.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  obtain ⟨s, hs⟩ := algLocus_finite qbar (f x)
  simp_rw [hs]
  exact (eventually_all_finset s).mpr fun q hq =>
    eventuallyEq_on_algLocus_of_nashAt (hf.aeval_qbar q) .zero ((hs _).mp (algLocus_self _ _) q hq)

theorem eventually_leftInverse_on_algLocus {f : (I → ℂ) → J → ℂ} {g : (J → ℂ) → I → ℂ}
    (hf : NashAt x f) (hg : NashAt (f x) g) (h : g (f x) = x) :
    ∀ᶠ v in 𝓝[algLocus qbar x] x, g (f v) = v := by
  simp_rw [funext_iff]
  exact eventually_all.mpr fun i => eventuallyEq_on_algLocus_of_nashAt ((hg.comp hf).apply i) (.eval i) (congrFun h i)

omit [NashTheory] in
theorem nhdsWithin_algLocus_le_qbar (K : CF) :
    𝓝[algLocus K x] x ≤ 𝓝[algLocus qbar x] x := by
  obtain ⟨B, _, π, g, h⟩ := Parametrization.exists_param x
  have c : Continuous (fun v : I → ℂ => v ∘ π) :=
    continuous_pi fun _ => continuous_apply _
  apply nhdsWithin_le_of_mem
  rw [← eventually_mem_set, eventually_nhdsWithin_iff]
  filter_upwards [h.right, (c.tendsto x).eventually h.locus] with v r a b
  rwa [← r (algLocus_anti bot_le b)]

theorem tendsto_algLocus_of_nashAt (K : CF) {f : (I → ℂ) → J → ℂ} (hf : NashAt x f) :
    Tendsto f (𝓝[algLocus K x] x) (𝓝[algLocus K (f x)] (f x)) := by
  -- Adjoin parameters b cutting out the locus of f x as a fiber;
  -- applying f and keeping parameters is still Nash, so maps absolute loci.
  refine tendsto_nhdsWithin_iff.mpr
    ⟨hf.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  obtain ⟨B, _, b, hb, e⟩ := algLocus_params_iff K (f x)
  let g := fun v : I ⊕ B → ℂ => Sum.elim (f (v ∘ Sum.inl)) (v ∘ Sum.inr)
  have hg : NashAt (Sum.elim x b) g := by
    have h : NashAt (Sum.elim x b) (fun v => f (v ∘ Sum.inl)) :=
      hf.comp_of_eq (.pi fun _ => .eval _) rfl
    refine NashAt.pi ?_
    rintro (j | i)
    · exact h.apply j
    · exact .eval (Sum.inr i)
  have c : Continuous (fun v : I → ℂ => Sum.elim v b) := by
    refine continuous_pi ?_
    rintro (i | j)
    · exact continuous_apply i
    · exact continuous_const
  have t : Tendsto (fun v => Sum.elim v b)
      (𝓝[algLocus K x] x)
      (𝓝[algLocus K (Sum.elim x b)] (Sum.elim x b)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(c.tendsto x).mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall (fun _ hv => algLocus_params hv hb)⟩
  have m := (tendsto_algLocus_qbar_of_nashAt hg).comp (t.mono_right (nhdsWithin_algLocus_le_qbar K))
  filter_upwards [(tendsto_nhdsWithin_iff.mp m).2] with v h
  exact (e _).mp (algLocus_anti bot_le h)


end

variable [NashTheory]

theorem exists_nashAt_of_sameCoordinateField (y : J → ℂ) (e : SameCoordinateField (range x) (range y)) :
    ∃ j, NashAt y j ∧ j y = x := by
  have hx (i) : x i ∈ aclQ y :=
    e.le (le_acl _ (subset_adjoin _ _ (mem_range_self i)))
  choose q hq he using fun i => exists_nash_of_mem (hx i)
  exact ⟨_, .pi hq, funext he⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
