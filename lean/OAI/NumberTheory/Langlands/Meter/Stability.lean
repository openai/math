module

public import OAI.NumberTheory.Langlands.CocycleCalculus
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.Langlands.CocycleUL
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULCompleteInput
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Stability of splittings

If unary labels of fixed law have edges converging to the edges of
a label, they converge along ultrafilters to right translates of that label.
This cellwise stability follows from uniqueness up to right shift in
the wire ultraproduct.
-/

namespace OAI.NumberTheory.Langlands.Meter

open Filter Topology MeasureTheory WireSys

variable {C : Ac} [Tensor C] {S : WireSys C} [S.Independent] [S.Complete] {X : C}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem tendsto_shift_small {I : Type} {U : Ultrafilter I}
    (m : I → S.Label X G) (n : S.Label X G) (hX : 0 < S.mass X)
    {μ : Measure G} [IsFiniteMeasure μ] (hm : ∀ᶠ i in U, (m i).law = μ)
    (h : ∀ s, Tendsto (fun i ↦ (m i).edge.cell s) U (𝓝 (n.edge.cell s))) :
    ∃ g, ∀ s, Tendsto (fun i ↦ (m i).cell s) U (𝓝 ((n.shift g).cell s)) := by
  obtain ⟨T, ⟨Q⟩⟩ := (bdd_const ⟨U⟩ S).exists_ul
  have := Q.independent
  have := Q.toRankUL.complete_of_complete
  obtain ⟨u, hu, -⟩ := Q.exists_repLabel_of_law m hm
  have hp : Q.RepLabel (fun i ↦ (m i).edge) (Q.diag.label n).edge := by
    rw [← Q.diag.label_edge]
    exact Q.repLabel_diag_iff.mpr h
  obtain ⟨g,hg⟩ := Splits.exists_shift (u := Q.diag.label n) (v := u) rfl (hu.eq_cross hu hp)
    (by rw [← Q.diag.mass_eq]; exact hX)
  refine ⟨g, Q.repLabel_diag_iff.mp ?_⟩
  rw [show Q.diag.label (n.shift g) = u from (push_shift ..).trans hg]
  exact hu

/-- Splitting stability at fixed law. -/
public theorem tendsto_shift {I : Type*} {U : Ultrafilter I}
    (m : I → S.Label X G) (n : S.Label X G) (hX : 0 < S.mass X)
    {μ : Measure G} [IsFiniteMeasure μ] (hm : ∀ᶠ i in U, (m i).law = μ)
    (h : ∀ s, Tendsto (fun i ↦ (m i).edge.cell s) U (𝓝 (n.edge.cell s))) :
    ∃ g, ∀ s, Tendsto (fun i ↦ (m i).cell s) U (𝓝 ((n.shift g).cell s)) := by
  let record i :=
    ((m i).law, fun s ↦ (dist ((m i).edge.cell s) (n.edge.cell s),
      fun g ↦ dist ((m i).cell s) ((n.shift g).cell s)))
  let f := Set.rangeFactorization record
  choose e he using (fun a : Set.range record ↦ a.property)
  have hef (i) : record (e (f i)) = record i := he (f i)
  obtain ⟨g,hg⟩ := tendsto_shift_small (U := U.map f) (m ∘ e) n hX (μ := μ)
    (eventually_map.mpr (hm.mono fun i hi ↦ (congrArg Prod.fst (hef i)).trans hi))
    (fun s ↦ tendsto_iff_dist_tendsto_zero.mpr (tendsto_map'_iff.mpr
      ((tendsto_iff_dist_tendsto_zero.mp (h s)).congr fun i ↦
        congrArg (fun p ↦ (p.2 s).1) (hef i).symm)))
  refine ⟨g, fun s ↦ tendsto_iff_dist_tendsto_zero.mpr
    ((tendsto_map'_iff.mp (tendsto_iff_dist_tendsto_zero.mp (hg s))).congr fun i ↦
      congrArg (fun p ↦ (p.2 s).2 g) (hef i))⟩

end OAI.NumberTheory.Langlands.Meter
