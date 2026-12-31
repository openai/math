module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.TwinCriterion
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.Meter.Finite
import OAI.NumberTheory.Langlands.Meter.Cell
import OAI.NumberTheory.Langlands.Meter.Push
import OAI.NumberTheory.Langlands.Meter.MulBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# From finite projective colors to a cocycle and back
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin

open scoped Ac

variable {C : Ac} [Tensor C] {X : C} (S : WireSys C)

namespace Colors

variable {I : Type} [MeasurableSpace I] [Fintype I] (p : Colors I X)

private def label : S.Label X I :=
  Meter.ofFinite _ _ (p.indep S) (p.spans S) id

private theorem color {s} (h : MeasurableSet s) :
    (p.label S).cell s = S.map (p.total s) ⊤ := by
  classical
  rw [label,Meter.cell_ofFinite h,p.range_sum]
  rfl

private theorem color_single [MeasurableSingletonClass I] (i : I) :
    (p.label S).cell {i} = S.map (p.proj i) ⊤ :=
  Meter.cell_singleton_ofFinite (Finset.mem_univ i)

end Colors

open Meter

private theorem some_cell {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (u : S.Label X I) (pos : 0 < S.mass X) :
    ∃ g, u.cell {g} ≠ ⊥ := by
  by_contra! h
  have k : (⊤ : S.pred X) = ⊥ := by
    simpa [h,show (⋃ i : I, {i}) = Set.univ from by ext; simp] using u.cell_biUnion (s := Finset.univ) (fun i _ => measurableSet_singleton i)
  have z : rk (⊥ : S.pred X) = 0 := S.len.bot
  rw [← k] at z
  exact pos.ne' z

private theorem edge_cell {G : Type} [Group G] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [S.Complete] [S.Independent] (u : S.Label X G) (g : G) :
    S.ten.cyl X (u.cell {g}) ⊓ S.ten.lcyl X (u.cell {g}) ≤ u.edge.cell {1} := by
  let a := u.cyl X
  let b := u.lcyl X
  change a.cell {g} ⊓ b.cell {g} ≤
    ((a.prod b⁻¹).map (fun p => p.1 * p.2) measurable_mul).cell {1}
  have i : b⁻¹.cell {g⁻¹} = b.cell {g} := by
    change (b.map _ measurable_inv).cell _ = _
    rw [cell_map _ (measurableSet_singleton _)]
    congr 1
    ext
    simp

  have hj : a.Joint b⁻¹ := (u.hasMul_cross u).joint
  rw [← i,← hj.cell_prod (measurableSet_singleton _) (measurableSet_singleton _),
    cell_map _ (measurableSet_singleton _)]
  apply cell_mono _ ((measurableSet_singleton _).prod (measurableSet_singleton _))
    (measurable_mul (measurableSet_singleton _))
  intro p hp
  change p.1 * p.2 = 1
  rw [show p.1 = g from hp.1,show p.2 = _ from hp.2]
  exact mul_inv_cancel g

public theorem MeterBridge.proved : MeterBridge where
  diagonal := by
    intro C _ S _ _ G _ _ h X nz p q i j k
    let : TopologicalSpace G := ⊥
    let : DiscreteTopology G := ⟨rfl⟩
    let : MeasurableSpace G := borel G
    let : BorelSpace G := ⟨rfl⟩
    have pos := h.pos X nz
    have coc : S.IsCocycle X (p.label S) := by
      refine ⟨pos, Read.hasMul (p := q.label S)
        ⟨measurable_fst, ?_⟩ ⟨measurable_snd, ?_⟩ ⟨measurable_mul, ?_⟩
        (Filter.Eventually.of_forall fun _ => rfl)⟩
      · apply Meter.ext
        intro s ms
        rw [cell_map _ ms,q.color S (measurable_fst ms),cyl12,cell_push,p.color S ms]
        exact i s

      · apply Meter.ext
        intro s ms
        rw [cell_map _ ms,q.color S (measurable_snd ms),lcyl,cell_push,p.color S ms]
        exact j s
      · apply Meter.ext
        intro s ms
        rw [cell_map _ ms,q.color S (measurable_mul ms),cyl13,cell_push,p.color S ms]
        exact k s
    obtain ⟨u,e,w⟩ := h.split _ coc
      (fun s => ⟨_,(p.color S (Set.Finite.measurableSet (Set.toFinite s))).symm⟩)
    obtain ⟨g,n⟩ := some_cell S u pos
    obtain ⟨Y,a,t⟩ := w {g}
    refine ⟨Y,a,?_, p.absorbs_range S h.faith _ _ ?_⟩
    · rintro rfl
      exact n (t.symm.trans (S.map_zero ..))
    rw [← p.color_single,show _ = _ from e]
    refine le_trans ?_ (edge_cell S u g)
    rw [← t]
    apply le_inf
    · rw [← wl_seq_wr,S.map_seq,S.ten.cyl_map,S.ten.cyl_top]
      exact S.map_mono _ le_top
    · rw [← wr_seq_wl,S.map_seq,S.ten.lcyl_map,S.ten.lcyl_top]
      exact S.map_mono _ le_top

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
