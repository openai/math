module

public import OAI.Yamabe.Continuation.PrincipalCharts
public import OAI.Yamabe.Gauge.AffineAction
import OAI.Yamabe.Gauge.ActionDifferential
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-! Applying the abstract comparison: principality from slices. -/

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology

open Gauge Manifolds Set Topology Filter

variable {G E : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : AffineAction G E) (U : Set E) (hs : a.Stable U)
  (slices : ∀ x ∈ U, ∃ B, Nonempty (a.Slice x B))

private theorem local_section {x B} (s : a.Slice x B) :
    ∃ t : a.OrbitSpace → E, ContinuousOn t (a.orbitProjection '' s.U) ∧ ∀ b, a.orbitProjection (t b) = b := by
  choose r hr using a.surjective_q
  refine ⟨fun b => s.proj (r b), ?_, fun b => (a.q_act _ _).trans (hr _)⟩
  rintro _ ⟨y,hy,rfl⟩
  apply ContinuousAt.continuousWithinAt
  suffices ContinuousAt (fun y => s.proj (r (a.orbitProjection y))) y by
    unfold ContinuousAt
    rw [← a.isOpenMap_q.map_nhds_eq a.continuous_q.continuousAt, tendsto_map'_iff]
    exact this
  have cg := s.smooth.continuousOn.continuousAt (s.isOpen.mem_nhds hy)
  have cp := a.continuous_act.continuousAt.comp (cg.inv.prodMk continuousAt_id)
  change ContinuousAt s.proj y at cp
  refine cp.congr ?_
  filter_upwards [s.isOpen.mem_nhds hy] with z hz
  obtain ⟨g,h⟩ := a.q_eq_q.mp (hr (a.orbitProjection z)).symm
  rw [← h]
  unfold AffineAction.Slice.proj
  rw [s.gauge_act _ hz, mul_inv_rev, a.mul_act, a.inv_act_act]

include hs slices in
private theorem split_act : HasLocalSections
    (fun x : U => (⟨a.orbitProjection x,x,x.property,rfl⟩ : a.orbitProjection '' U)) := by
  intro b
  obtain ⟨y,hy,h⟩ := b.property
  obtain ⟨_,⟨s⟩⟩ := slices y hy
  obtain ⟨t,ht,eq⟩ := local_section a s
  let V : Set (a.orbitProjection '' U) := Subtype.val ⁻¹' (a.orbitProjection '' s.U)
  have ct : Continuous (fun z : V => t z.val.val) :=
    ht.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.property)
  have tm (z : V) : t z.val.val ∈ U := by
    obtain ⟨w,hw,e⟩ := z.val.property
    obtain ⟨g,hg⟩ := a.q_eq_q.mp (e.trans (eq _).symm)
    exact hg ▸ hs g hw
  exact ⟨V, (a.isOpenMap_q _ s.isOpen).preimage continuous_subtype_val, ⟨y,s.mem,h⟩,
    ⟨_, ct.subtype_mk tm⟩, fun z => Subtype.ext (eq _)⟩

include hs slices in
public theorem principal_act : Nonempty (Principal G U ↥(a.orbitProjection '' U)) :=
  ⟨{
    p x := ⟨a.orbitProjection x,x,x.property,rfl⟩
    cont := (a.continuous_q.comp continuous_subtype_val).subtype_mk _
    split := split_act a U hs slices
    act g x := ⟨a.act g x, hs g x.property⟩
    action := (a.continuous_act.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    one x := Subtype.ext (a.one_act _)
    mul g h x := Subtype.ext (a.mul_act _ _ _)
    free x := by
      intro g h e
      obtain ⟨_,⟨s⟩⟩ := slices x x.property
      exact mul_right_cancel ((s.gauge_act g s.mem).symm.trans
        ((congrArg s.gauge (congrArg Subtype.val e)).trans (s.gauge_act h s.mem)))
    orbit x y := by
      rw [Subtype.ext_iff, a.q_eq_q]
      exact exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    track x g hx hy := by
      have cx := continuous_subtype_val.comp hx
      have cy := continuous_subtype_val.comp hy
      refine continuous_iff_continuousAt.mpr fun z => ?_
      obtain ⟨_,⟨s⟩⟩ := slices (x z) (x z).property
      have c₁ := s.smooth.continuousOn.continuousAt (s.isOpen.mem_nhds s.mem)
      have c₂ := s.smooth.continuousOn.continuousAt (s.isOpen.mem_nhds (s.stable (g z) s.mem))
      refine ((c₂.comp_of_eq cy.continuousAt rfl).div'
        (c₁.comp_of_eq cx.continuousAt rfl)).congr ?_
      filter_upwards [cx.tendsto z (s.isOpen.mem_nhds s.mem)] with w hw
      exact div_eq_iff_eq_mul.mpr (s.gauge_act (g w) hw)
  }⟩

end Yamabe.Continuation.RationalCohomology

end OAI
