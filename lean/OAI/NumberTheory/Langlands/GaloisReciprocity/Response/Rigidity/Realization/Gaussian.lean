module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Rescale
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Difference

/-!
# Gaussian law of realized markers
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open _root_.MeasureTheory
open Canvas

namespace Realization

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X] {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {g : Graph b M} {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
  (R : Realization g A)

private lemma unit_normal (h : Resolved R.D) (dim : 4 ≤ Fintype.card ι)
    {v : M} (hv : ‖v‖ = 1) {e : Vec ι} (he : ‖e‖ = 1) :
    Normal (R.Z v e) := by
  obtain ⟨hn, hadd, hp, y, hy, ht⟩ := R.unit_geom h dim hv he
  refine Normal.diff R.pos _ _ _ (R.law hv (unit_ne he))
    (R.law hv (neg_ne_zero.mpr (unit_ne he))) hp hn hadd ?_
  let := Ranked.metricSpace A
  have := RankMetric.topologicalLattice A
  have c : Continuous (nrk : A → ℝ) := continuous_rk.div_const _
  have ht' : ∀ᵐ a : ℝ × ℝ ∂volume,
      Tendsto (fun n => (R.line v (y n)).ge a.2) atTop (𝓝 ((R.line v (-e)).ge a.2)) :=
    Measure.quasiMeasurePreserving_snd.ae (Score2.ae_tendsto_ge ht)
  filter_upwards [ht'] with a ha
  exact le_of_tendsto_of_tendsto' (((c.tendsto _).comp ha).const_mul _)
    ((c.tendsto _).comp (tendsto_const_nhds.inf_nhds ha))
    (fun n => R.rectangle hv (hy n).1 (hy n).2 _ _)

lemma output_gaussian (h : Resolved R.D) (dim : 4 ≤ Fintype.card ι) :
    R.Output R.Z := by
  refine R.output h fun v x => ?_
  change Normal (R.Z v x)
  rcases R.cases_Z h v x with he | ⟨z,e,a,hz,he,ha,heq⟩
  · rw [he]; exact Normal.zero R.pos
  · rw [heq]; exact (R.unit_normal h dim hz he).scale ha

end Realization
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
