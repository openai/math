module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

/-!
# Pulling width data into samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J}

open scoped Topology

variable {P : PairYears K S} {r : ℝ}

lemma Spans.pull (h : P.Spans U r) (f : V.Reindex U) : (P.pull f).Spans V r := by
  obtain ⟨s,hpos,t,ht,he⟩ := h
  exact ⟨fun i => s (f i), hpos, t ∘ f, ht.comp f.tendsto, f.tendsto.eventually he⟩

variable {R : J → Type} {Z : ∀ i, UFrame (R i)}

lemma Spans.pieces (h : P.Spans U r) (f : (V.bind Z).Reindex U) :
    ∃ t : J → ℝ, Tendsto t V.f (𝓝 r) ∧
      ∀ᶠ j in V.f, (P.pull (fun k => f ⟨j,k⟩)).Spans (Z j) (t j) := by
  obtain ⟨s,hpos,u,hu,he⟩ := h.pull f
  let v (j : J) (k : R j) := u ⟨j,k⟩
  let t j := (Z j).f.limUnder (v j)
  have near {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ j in V.f, t j ∈ Metric.closedBall r ε ∧ Tendsto (v j) (Z j).f (𝓝 (t j)) := by
    filter_upwards [V.eventually_bind.mp (hu.eventually (Metric.closedBall_mem_nhds r hε))] with j hj
    obtain ⟨x,hx,h⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall r ε)
      ((Z j).ultra.map (v j)) hj
    change Tendsto (v j) (Z j).f (𝓝 x) at h
    rw [show t j = x from h.limUnder_eq]
    exact ⟨hx,h⟩
  have ht : Tendsto t V.f (𝓝 r) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => (near hε).mono fun _ => And.left
  refine ⟨t, ht, ?_⟩
  filter_upwards [near hpos, ht.eventually (lt_mem_nhds hpos), V.eventually_bind.mp he]
    with j hj hp hj'
  exact ⟨fun k => s ⟨j,k⟩, hp, v j, hj.2, hj'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
