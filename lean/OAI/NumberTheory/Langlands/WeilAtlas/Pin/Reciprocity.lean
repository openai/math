module

public import OAI.NumberTheory.Langlands.WeilAtlas.Transition
public import OAI.GroupTheory.Langlands.TopTransfer
import OAI.GroupTheory.Langlands.TopAbMore
import OAI.NumberTheory.Langlands.Subgroup.IndexDense

/-!
# Reciprocity in an atlas

Consequences of abelianization and the norm law.
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.WeilAtlas.Pin

open GroupTheory.Langlands Langlands Topology.Langlands

variable {S : Site} {P : Formation S}
  {K F G : S.Obj} {T : Atlas P K} {a : Arrow K F}
  {D : Type} [Group D] [TopologicalSpace D] (p : Pin T a D)

def art : P.A F →ₜ* TopAb (AbsGal F) :=
  letI := p.tg
  p.isTopAb.lift ((TopAb.mk _).comp p.gal)

theorem art_cl (x) : p.art (p.cl x) = TopAb.mk _ (p.gal x) :=
  letI := p.tg
  p.isTopAb.lift_apply _ x

theorem lift_art (y σ) (h : p.art y = TopAb.mk _ σ) :
    ∃ x, p.cl x = y ∧ p.gal x = σ :=
  lift_dense_topAb p.gal p.cl.toMonoidHom p.art p.dense p.surjective
    (p.proper.isCompact_preimage isCompact_singleton) p.art_cl y σ h

variable (g : Arrow F G)

theorem index_over : (p.over g).index = g.base.degree :=
  (g.range.index_comap_of_denseRange g.op p.gal.toMonoidHom p.dense).trans (g.index_range g.fin)

theorem norm_group : (P.norm g.base).range = (p.over g).map p.cl.toMonoidHom := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (p.res g).surjective z
    exact ⟨x, x.prop, (p.strict_res g).cl_norm x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ((p.strict_res g).cl_norm ⟨x, hx⟩).symm⟩

include p in
theorem norm_open : IsOpen ((P.norm g.base).range : Set (P.A F)) := by
  have := p.tg
  rw [p.norm_group g]
  exact p.isTopAb.isOpenQuotientMap.isOpenMap _ (g.op.preimage p.gal.continuous)

/-- Index saturation criterion, useful for identifying class fields. -/
theorem over_of_index (U : Subgroup (P.A F)) (hU : (P.norm g.base).range ≤ U)
    (hi : U.index = g.base.degree) (hd : g.base.degree ≠ 0) :
    p.over g = U.comap p.cl.toMonoidHom := by
  rw [p.norm_group, Subgroup.map_le_iff_le_comap] at hU
  have e := Subgroup.relIndex_mul_index hU
  rw [U.index_comap_of_surjective (f := p.cl.toMonoidHom) p.surjective, hi, p.index_over] at e
  exact le_antisymm hU (Subgroup.relIndex_eq_one.mp (mul_right_cancel₀ hd (e.trans (one_mul _).symm)))

theorem norm_of_art_one (y) (h : p.art y = 1) : y ∈ (P.norm g.base).range := by
  obtain ⟨x, rfl, hx⟩ := p.lift_art y 1 (by rw [h, map_one])
  rw [p.norm_group]
  exact ⟨x, show p.gal x ∈ g.range from hx.symm ▸ g.range.one_mem, rfl⟩

include p in
theorem norm_equiv (f : GArrow F G) (hcomm : ∀ σ τ : f.base.Gal, σ * τ = τ * σ) :
    Nonempty ((P.A F ⧸ (P.norm f.base).range) ≃* f.base.Gal) := by
  have := p.tg
  let : CommGroup f.base.Gal := { mul_comm := hcomm }
  let : TopologicalSpace f.base.Gal := ⊥
  have : DiscreteTopology f.base.Gal := ⟨rfl⟩
  have hf := WeilChain.continuous_of_ker f.q (by rw [f.ker]; exact f.op)
  let q : D →ₜ* f.base.Gal := ⟨p.proj f, hf.comp p.gal.continuous⟩
  let r := (p.isTopAb.lift q).toMonoidHom
  have eq (x) : r (p.cl x) = p.proj f x := p.isTopAb.lift_apply q x
  have onto : Function.Surjective r := by
    intro y
    obtain ⟨x, rfl⟩ := p.onto f y
    exact ⟨_, eq x⟩
  refine ⟨(QuotientGroup.quotientMulEquivOfEq ?_).trans
    (QuotientGroup.quotientKerEquivOfSurjective r onto)⟩
  rw [p.norm_group f.toArrow]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (eq x).trans ((f.one_iff _).mpr hx)
  · intro h
    obtain ⟨x, rfl⟩ := p.surjective y
    exact ⟨x, (f.one_iff _).mp ((eq x).symm.trans h), rfl⟩

variable {p g} {D' : Type} [Group D'] [TopologicalSpace D']
  {a' : Arrow K G} {p' : Pin T a' D'} {j : D' →* D} (h : p.Strict p' g j)

include h

theorem Strict.art_norm (y) :
    p.art (P.norm g.base y) = TopAb.map g.galMap (p'.art y) := by
  obtain ⟨x, rfl⟩ := p'.surjective y
  rw [← h.cl_norm, p.art_cl, h.gal, p'.art_cl, TopAb.map_mk]

theorem Strict.norm_pullback (y σ) (hy : p.art y = TopAb.map g.galMap σ) :
    ∃ z, P.norm g.base z = y ∧ p'.art z = σ := by
  obtain ⟨σ, rfl⟩ := TopAb.surjective_mk _ σ
  rw [TopAb.map_mk] at hy
  obtain ⟨x, rfl, hx⟩ := p.lift_art _ _ hy
  obtain ⟨x, rfl⟩ := (h.mem x).mpr ⟨_, hx.symm⟩
  rw [h.gal] at hx
  exact ⟨_, (h.cl_norm x).symm, by rw [p'.art_cl, g.injective_galMap g.fin hx]⟩

theorem Strict.art_map (y) :
    p'.art (P.map g.base y) = TopAb.transfer g.galMap (p.art y) := by
  have op : IsOpenEmbedding g.galMap :=
    ⟨(g.galMap.continuous.isClosedEmbedding (g.injective_galMap g.fin)).isEmbedding, g.op⟩
  obtain ⟨x, rfl⟩ := p.surjective y
  rw [← h.ver_cl, p.art_cl, TopAb.transfer_mk _ op]
  refine (map_ver _ _ p'.art.toMonoidHom x).trans ?_
  have e : p'.art.toMonoidHom.comp p'.cl.toMonoidHom =
      (TopAb.mk _).toMonoidHom.comp p'.gal.toMonoidHom := MonoidHom.ext p'.art_cl
  rw [e]
  refine (ver_natural _ _ _ p.gal.toMonoidHom p'.gal.toMonoidHom op.injective h.inj
    h.gal (fun x => (h.mem x).mpr) ?_ x).symm
  rw [show j.range = p.over g from Subgroup.ext h.mem, p.index_over]
  exact (g.index_range g.fin).symm

end OAI.NumberTheory.Langlands.WeilAtlas.Pin
