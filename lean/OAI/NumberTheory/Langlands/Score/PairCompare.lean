module

public import OAI.NumberTheory.Langlands.Normalized
import OAI.Probability.Langlands.LawLimit.LawMoment
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Pair comparison

When score pairs have fixed normalized marginal laws, agreement on all rectangles up
to vanishing relative error implies agreement on pairing up to vanishing relative error.
Used after specialization at shallow frequency slots.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands

namespace Score

open Probability.Langlands

private theorem compare_laws {ι : Type*} {l : Filter ι}
    {ρ τ : ι → Measure (ℝ × ℝ)} {x y : Measure ℝ} [IsFiniteMeasure x] [IsFiniteMeasure y]
    (hr : ∀ᶠ i in l, IsProbabilityMeasure (ρ i) ∧ (ρ i).fst = x ∧ (ρ i).snd = y)
    (ht : ∀ᶠ i in l, IsProbabilityMeasure (τ i) ∧ (τ i).fst = x ∧ (τ i).snd = y)
    (hx : Integrable (fun a => a^2) x) (hy : Integrable (fun a => a^2) y)
    (h : ∀ s t, Tendsto (fun i => (ρ i).real (Ici s ×ˢ Ici t) - (τ i).real (Ici s ×ˢ Ici t))
      l (𝓝 0)) :
    Tendsto (fun i => (∫ z, z.1 * z.2 ∂ρ i) - ∫ z, z.1 * z.2 ∂τ i) l (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨a,ha,rfl,rfl⟩ := LawLimit.of_fixed_marginals (hr.filter_mono hu)
  obtain ⟨b,hb,bx,by'⟩ := LawLimit.of_fixed_marginals (ht.filter_mono hu)
  have := ha.prob
  have := hb.prob
  have ra := (hr.filter_mono hu).mono fun _ hi => hi.2
  have tb := (ht.filter_mono hu).mono fun _ hi => hi.2
  rw [← bx, ← by'] at tb
  have eq : a = b := by
    apply measure_ext_Ici_prod
    intro s t
    have e := tendsto_nhds_unique ((ha.real_rect ra measurableSet_Ici measurableSet_Ici).sub
      (hb.real_rect tb measurableSet_Ici measurableSet_Ici)) ((h s t).mono_left hu)
    rw [← ofReal_measureReal (μ := a), ← ofReal_measureReal (μ := b), sub_eq_zero.mp e]
  subst b
  simpa only [sub_self] using (ha.cross_fixed ra hx hy).sub (hb.cross_fixed tb hx hy)

section

variable {A : Type*} [CompleteLattice A] [Ranked A] [CutOK A] (F G : Score A)

private theorem margins :
    (F.npairLaw G).fst = F.nlaw ∧ (F.npairLaw G).snd = G.nlaw := by
  simp only [npairLaw, nlaw, Measure.fst, Measure.snd, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable, ← law_pairGrid,
    ← (F.realizes_fst G).law, ← (F.realizes_snd G).law, and_self]

end

variable {ι : Type*} {l : Filter ι}
    {A : ι → Type*} [∀ i, CompleteLattice (A i)] [∀ i, Ranked (A i)] [∀ i, CutOK (A i)]
    {B : ι → Type*} [∀ i, CompleteLattice (B i)] [∀ i, Ranked (B i)] [∀ i, CutOK (B i)]
    {F G : ∀ i, Score2 (A i)} {F' G' : ∀ i, Score2 (B i)}
    {x y : Measure ℝ}

theorem tendsto_npair_diff
    (h : ∀ᶠ i in l, 0 < rk (⊤ : A i) ∧ (F i).nlaw = x ∧ (G i).nlaw = y)
    (h' : ∀ᶠ i in l, 0 < rk (⊤ : B i) ∧ (F' i).nlaw = x ∧ (G' i).nlaw = y)
    (hrect : ∀ s t, Tendsto (fun i => nrk ((F i).ge s ⊓ (G i).ge t) -
      nrk ((F' i).ge s ⊓ (G' i).ge t)) l (𝓝 0)) :
    Tendsto (fun i => (F i).npair (G i) - (F' i).npair (G' i)) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl|_
  · simp
  obtain ⟨i,_,rfl,rfl⟩ := h.exists
  simp_rw [npair_eq_integral]
  apply compare_laws (x := (F i).nlaw) (y := (G i).nlaw)
  · filter_upwards [h] with j hj
    exact ⟨isProbabilityMeasure_npairLaw _ _ hj.1, (margins ..).1.trans hj.2.1,
      (margins ..).2.trans hj.2.2⟩
  · filter_upwards [h'] with j hj
    exact ⟨isProbabilityMeasure_npairLaw _ _ hj.1, (margins ..).1.trans hj.2.1,
      (margins ..).2.trans hj.2.2⟩
  · exact Integrable.smul_measure (F i).2 ENNReal.ofReal_ne_top
  · exact Integrable.smul_measure (G i).2 ENNReal.ofReal_ne_top
  · simpa only [npairLaw_real_Ici_prod_Ici]

end Score
end OAI.NumberTheory.Langlands
