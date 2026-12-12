module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.NashLoci
public import OAI.Analysis.GenericTuples

import OAI.Analysis.AnalyticContinuation
import OAI.Analysis.Nash.Operations
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Continuous algebraic selections are analytic

A continuous function whose values are algebraic over a finite tuple of
analytic functions is analytic. The one-variable argument finds a Nash branch
on a portion of the nonanalyticity set by Baire category. Subtracting the
branch and using removable singularities then gives analyticity along lines.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set Filter Topology MvPolynomial OAI.Analysis OAI.Analysis.Nash

variable {ι : Type}

lemma eventually_mem_rationalLocus {T : Type*} {l : Filter T} [Finite ι]
    {x : ι → ℂ} {y : T → ι → ℂ}
    (h : ∀ p : MvPolynomial ι ℚ, aeval x p = 0 → ∀ᶠ t in l, aeval (y t) p = 0) :
    ∀ᶠ t in l, y t ∈ algLocus ⊥ x := by
  obtain ⟨s, hs⟩ := algLocus_finite ⊥ x
  simp_rw [hs]
  have sur : Function.Surjective (algebraMap ℚ (⊥ : CF)) := by
    intro a
    obtain ⟨q, e⟩ := IntermediateField.mem_bot.mp a.property
    exact ⟨q, Subtype.ext e⟩
  refine (eventually_all_finset s).mpr fun p hp => ?_
  obtain ⟨p, rfl⟩ := map_surjective _ sur p
  have hx := (hs _).mp (algLocus_self _ _) _ hp
  simp_rw [aeval_map_algebraMap] at hx ⊢
  exact h p hx

def adjoinCoordinate (x : ι → ℂ) (a : ℂ) : Option ι → ℂ := fun i => i.elim a x

lemma continuousOn_adjoinCoordinate {T : Type*} [TopologicalSpace T] {x : T → ι → ℂ} {f : T → ℂ}
    {s : Set T} (hx : ContinuousOn x s) (hf : ContinuousOn f s) :
    ContinuousOn (fun t => adjoinCoordinate (x t) (f t)) s :=
  continuousOn_pi.mpr (Option.rec hf (continuousOn_pi.mp hx))

variable [Fintype ι]

lemma exists_eventuallyEq_nashBranch [Parametrization] [NashTheory] {T : Type}
    [TopologicalSpace T] [BaireSpace T] [Nonempty T]
    {x : T → ι → ℂ} {f : T → ℂ}
    (hx : Continuous x) (hf : Continuous f)
    (ha : ∀ t, f t ∈ aclQ (x t)) :
    ∃ t g, NashAt (x t) g ∧ f =ᶠ[𝓝 t] g ∘ x := by
  have c : Continuous (fun t => adjoinCoordinate (x t) (f t)) :=
    continuousOn_univ.mp (continuousOn_adjoinCoordinate hx.continuousOn hf.continuousOn)
  obtain ⟨t, ht⟩ := (dense_of_mem_residual (eventually_aeval_zero_residual (k := ℚ)
    isOpen_univ c.continuousOn)).nonempty
  have tc := tendsto_nhdsWithin_iff.mpr ⟨c.tendsto t, eventually_mem_rationalLocus (ht trivial)⟩
  obtain ⟨g, hg, he⟩ := exists_nash_of_mem (ha t)
  have hk : NashAt (adjoinCoordinate (x t) (f t)) (fun z => g (z ∘ some)) :=
    hg.comp_of_eq (.pi fun _ => .eval _) rfl
  exact ⟨t, g, hg, tc.eventually ((eventuallyEq_on_algLocus_of_nashAt (NashAt.eval none) hk he.symm).filter_mono
    (nhdsWithin_algLocus_le_qbar ⊥))⟩

omit [Fintype ι] in
lemma exists_polynomial_multiple {x : ι → ℂ} {a : ℂ} (ha : a ∈ aclQ x) (hne : a ≠ 0) :
    ∃ (p : MvPolynomial (Option ι) ℚ) (q : MvPolynomial ι ℚ),
      aeval x q ≠ 0 ∧ a * aeval (adjoinCoordinate x a) p = aeval x q := by
  have h : IsAlgebraic (Algebra.adjoin ℚ (range x)) a :=
    IntermediateField.isAlgebraic_adjoin_iff.mp (IntermediateField.mem_acl.mp ha)
  obtain ⟨t, ht, r, hr, e⟩ := h.exists_nonzero_eq_adjoin_mul (by simpa)
  have ht' : t ∈ Algebra.adjoin ℚ (range x ∪ {a}) := by
    rw [Algebra.adjoin_union_eq_adjoin_adjoin]
    exact ht
  have hs : range x ∪ {a} ⊆ range (adjoinCoordinate x a) :=
    union_subset (range_subset_iff.mpr fun i => ⟨some i, rfl⟩)
      (singleton_subset_iff.mpr ⟨none, rfl⟩)
  have hp := Algebra.adjoin_mono hs ht'
  rw [Algebra.adjoin_range_eq_range_aeval] at hp
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, hq⟩ := le_of_eq (Algebra.adjoin_range_eq_range_aeval ℚ x) r.property
  refine ⟨p, q, ?_⟩
  change aeval x q = _ at hq
  rw [hq]
  exact ⟨fun h => hr (Subtype.ext h), e⟩

variable {d : Set ℂ}

lemma analyticOnNhd_of_ne_zero (hd : IsOpen d) (hc : IsPreconnected d)
    {x : ℂ → ι → ℂ} {f : ℂ → ℂ}
    (hx : AnalyticOnNhd ℂ x d) (hf : ContinuousOn f d)
    (ha : ∀ z ∈ d, f z ∈ aclQ (x z))
    (ag : ∀ z ∈ d, f z ≠ 0 → AnalyticAt ℂ f z) :
    AnalyticOnNhd ℂ f d := by
  by_cases e : ∀ z ∈ d, f z = 0
  · exact fun z hz => analyticAt_const.congr (Eventually.mono
      (show ∀ᶠ y in 𝓝 z, y ∈ d from hd.mem_nhds hz) fun y hy => (e y hy).symm)
  push Not at e
  have op : IsOpen {z | z ∈ d ∧ f z ≠ 0} :=
    hf.isOpen_inter_preimage hd isOpen_compl_singleton
  obtain ⟨t, ⟨ht, hn⟩, r⟩ := (dense_of_mem_residual
    (eventually_aeval_zero_residual (k := ℚ) hd
      (continuousOn_adjoinCoordinate hx.continuousOn hf))).inter_open_nonempty _ op e
  obtain ⟨p, q, hq, hp⟩ := exists_polynomial_multiple (ha t ht) hn
  let g := fun z => f z * aeval (adjoinCoordinate (x z) (f z)) p
  have eq : g =ᶠ[𝓝 t] fun z => aeval (x z) q := by
    specialize r ht (X none * p - rename some q)
    simp only [map_sub, map_mul, aeval_X, aeval_rename, sub_eq_zero] at r
    exact r hp
  have cg : ContinuousOn g d := by
    have c : Continuous (fun z : Option ι → ℂ => aeval z p) :=
      continuous_iff_continuousAt.mpr fun _ =>
        (AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (analyticAt_pi_iff.mp analyticAt_id) p).continuousAt
    exact hf.mul (c.comp_continuousOn (continuousOn_adjoinCoordinate hx.continuousOn hf))
  have gg z (hz : z ∈ d) (ne : g z ≠ 0) : AnalyticAt ℂ g z := by
    have af := ag z hz (left_ne_zero_of_mul ne)
    exact af.mul (AnalyticAt.aeval_mvPolynomial (Option.rec af (analyticAt_pi_iff.mp (hx z hz))) p)
  have aq : AnalyticOnNhd ℂ (fun z => aeval (x z) q) d :=
    fun z hz => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hx z hz)) q
  intro z hz
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (hf.continuousAt (hd.mem_nhds hz))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hd.mem_nhds hz),
    eventually_ne_zero_of_eq_analytic_germ hd hc cg gg aq ht hq eq z hz] with y yd ne
  exact (ag y yd (left_ne_zero_of_mul ne)).differentiableAt

variable [Parametrization] [NashTheory]

lemma analyticOnNhd_of_algebraic_selection {x : ℂ → ι → ℂ} {f : ℂ → ℂ} (hd : IsOpen d)
    (hx : AnalyticOnNhd ℂ x d) (hf : ContinuousOn f d)
    (ha : ∀ z ∈ d, f z ∈ aclQ (x z)) :
    AnalyticOnNhd ℂ f d := by
  by_contra bad
  let s := d ∩ {z | AnalyticAt ℂ f z}ᶜ
  have : Nonempty s := by
    unfold AnalyticOnNhd at bad
    push Not at bad
    exact (show s.Nonempty from bad).to_subtype
  have : LocallyCompactSpace s := (hd.isLocallyClosed.inter
    (isOpen_analyticAt ℂ f).isClosed_compl.isLocallyClosed).locallyCompactSpace
  obtain ⟨⟨t, ht⟩, g, hg, e⟩ := exists_eventuallyEq_nashBranch
    (show Continuous (s.domRestrict x) from
      (hx.continuousOn.mono inter_subset_left).domRestrict)
    (show Continuous (s.domRestrict f) from
      (hf.mono inter_subset_left).domRestrict) (fun z => ha _ z.property.1)
  change NashAt (x t) g at hg
  have he : ∀ᶠ z in 𝓝 t, z ∈ s → f z = g (x z) := by
    obtain ⟨u, hu, h⟩ := (mem_nhds_subtype ..).mp e
    filter_upwards [hu] with z hz m
    exact h (show (⟨z, m⟩ : s) ∈ _ from hz)
  obtain ⟨u, ⟨ou, tu, cu⟩, hu⟩ :=
    (LocallyConnectedSpace.open_connected_basis t).mem_iff.mp
      ((he.and ((hx t ht.1).continuousAt.eventually hg.eventually)).and
        (show ∀ᶠ z in 𝓝 t, z ∈ d from hd.mem_nhds ht.1))
  have sub : u ⊆ d := fun _ m => (hu m).2
  have ng z (hz : z ∈ u) : NashAt (x z) g := (hu hz).1.2
  have ag : AnalyticOnNhd ℂ (g ∘ x) u :=
    fun z hz => (ng z hz).analyticAt.comp (hx z (sub hz))
  have h : AnalyticOnNhd ℂ (f - g ∘ x) u := by
    refine analyticOnNhd_of_ne_zero ou cu.isPreconnected (hx.mono sub)
      ((hf.mono sub).sub ag.continuousOn)
      (fun z hz => sub_mem (ha z (sub hz)) (ng z hz).mem_aclQ) ?_
    intro z hz hn
    have af : AnalyticAt ℂ f z := by
      by_contra he
      exact hn (sub_eq_zero.mpr ((hu hz).1.1 ⟨sub hz, he⟩))
    exact af.sub (ag z hz)
  exact ht.2 (by simpa using (h t tu).add (ag t tu))

/-- A continuous function whose values are algebraic over finitely
many analytic functions is itself analytic. -/
theorem analyticAt_of_algebraic_selection {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {t : E} {x : E → ι → ℂ} {f : E → ℂ}
    (hx : AnalyticAt ℂ x t)
    (hf : ∀ᶠ y in 𝓝 t, ContinuousAt f y)
    (ha : ∀ᶠ y in 𝓝 t, f y ∈ aclQ (x y)) :
    AnalyticAt ℂ f t := by
  obtain ⟨d, hd, od, td⟩ := mem_nhds_iff.mp (hx.eventually_analyticAt.and (hf.and ha))
  apply Analytic.analyticAt_of_lines
  filter_upwards [od.mem_nhds td] with y hy
  refine ⟨(hd hy).2.1, fun v => ?_⟩
  let l (z : ℂ) := y + z • v
  have al : ∀ z, AnalyticAt ℂ l z :=
    fun _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have af : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' d) :=
    analyticOnNhd_of_algebraic_selection (x := x ∘ l)
      (od.preimage (continuous_iff_continuousAt.mpr fun z => (al z).continuousAt))
      (fun z hz => (hd hz).1.comp (al z))
      (fun z hz => ((hd hz).2.1.comp (al z).continuousAt).continuousWithinAt)
      (fun _ hz => (hd hz).2.2)
  exact (af 0 (by simpa [l])).differentiableAt

end OAI.NumberTheory.Transcendence.IteratedPeriods
