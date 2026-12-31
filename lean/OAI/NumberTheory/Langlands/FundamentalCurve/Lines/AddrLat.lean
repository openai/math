module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.Profile.LayerInduction

/-!
# Diagonal depths as lattice values
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Place

namespace Lines

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [T2Space G]
    {R : Arith} (L : Lines G R)

    [SecondCountableTopology G]

theorem big_cell (K : Set (TimeGroup G)) (hc : IsCompact K) :
    ∃ U : Profile.Cell G, K ⊆ U ∧ 0 < U.size := by
  obtain ⟨U,_,_,_,h⟩ := Profile.Cell.exists_mem
    (z := (1 : TimeGroup G)) univ_mem
  let V : Profile.Cell G := ⟨K,hc.measurableSet,hc.closure⟩
  exact ⟨V ⊔ U, show V ≤ _ from le_sup_left, h.trans_le (Profile.Cell.size_le le_sup_right)⟩

theorem fits (b : Profile G) :
    ∃ (U : Profile.Cell G) (hU : 0 < U.size) (x : (L.box U hU).Lat R.unit),
      x.form = L.negative b := by
  obtain ⟨U,hK,hU⟩ := big_cell _ b.suppCell.compact_coe
  obtain ⟨c,hc⟩ := b.bdd
  have hn : 0 ≤ c := (norm_nonneg _).trans (hc 1)
  have hb : b ≤ U.layer c := by
    intro z
    by_cases hz : 0 < b z
    · have hmem := hK (subset_closure (Profile.mem_suppCell.mpr hz))
      rw [Profile.Cell.layer_mem' hmem hn]
      exact (Real.le_norm_self _).trans (hc z)
    · exact (le_of_not_gt hz).trans ((U.layer c).nonneg z)
  refine ⟨U,hU,⟨_, -c, 0, ?_,?_⟩,rfl⟩
  · change (L.box U hU).path (-c) + 0 ≤ _
    rw [add_zero,L.negative_box _ _ hn]
    exact L.negative_anti hb
  · change _ ≤ (L.box U hU).path 0 + 0
    rw [add_zero,(L.box U hU).path_zero]
    exact L.negative_le b


variable {U : Profile.Cell G} {hU : 0 < U.size}

omit [T2Space G] [SecondCountableTopology G] in
theorem depth_lat [R.TraceKit] {b : Profile G} {x : (L.box U hU).Lat R.unit}
    (hx : x.form = L.negative b) (e : (L.box U hU).Eval) :
    -e.value x = L.depth e b := by
  have edge : x.Edge 0 (L.sheet b) := by
    change Form.Edge _ _ _
    rw [hx]
    exact Form.Edge.of_shadow R.unit (L.negative_le b) _ (Sb.proj_epic _) (Sb.ker_proj _)
  rw [depth,e.loss_eq_len edge.isLocal,ENNReal.toReal_ofReal (e.len_nonneg _),
    ← e.value_sub edge, e.value_zero, zero_sub]

theorem addr_ae [HaveAddress] {p : TimeGroup G → Prop}
    (h : ∀ᵐ z ∂kappa G, p z) :
    ∀ᵐ e ∂(L.box U hU).law, p (L.addr e) := by
  have g := L.address U hU
  have h' := ae_restrict_of_ae (s := U) h
  rw [← g.map] at h'
  have a := ae_of_ae_map g.continuous.aemeasurable h'
  rw [ae_iff] at a ⊢
  rw [Measure.smul_apply,smul_eq_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (ENNReal.ofReal_pos.mpr hU).ne'

end Lines
end OAI.NumberTheory.Langlands.FundamentalCurve
