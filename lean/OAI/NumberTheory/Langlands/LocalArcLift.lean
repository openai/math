module

public import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-!
# Realizing local extensions by local arcs

Given a prolongation at a finite place and a finite extension of the local
field, realize it along an arc preserving the point (in closure-hom sense:
factor given local `ClosureHom` as the arc's `g` followed by isomorphism).
For P6 passage to finite extensions. We use Galois theory rather than
invoking Krasner again here: a given open local Galois subgroup is the
preimage of some open global subgroup. No control required on the other
places of the extension.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.Topology

private theorem exists_open_comap
    {A B : Type} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [TotallyDisconnectedSpace B]
    (f : A →ₜ* B) (hf : IsInducing f) (U : OpenSubgroup A) :
    ∃ V : OpenSubgroup B, V.toSubgroup.comap f.toMonoidHom = U.toSubgroup := by
  obtain ⟨s, hopen, hs⟩ := hf.isOpen_iff.mp U.isOpen
  have h1 : 1 ∈ s := map_one f ▸ (show f 1 ∈ s from (show 1 ∈ f ⁻¹' s by rw [hs]; exact U.one_mem))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen h1
  let q := QuotientGroup.mk' N.toSubgroup
  let g := q.comp f.toMonoidHom
  let V := (U.toSubgroup.map g).comap q
  have op : IsOpen (V : Set B) := by
    refine V.isOpen_of_mem_nhds (Filter.mem_of_superset (N.isOpen.mem_nhds N.one_mem) ?_)
    intro x hx
    change q x ∈ U.toSubgroup.map g
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact Subgroup.one_mem _
  refine ⟨⟨V, op⟩, Subgroup.comap_map_eq_self ?_⟩
  intro x hx
  change x ∈ (U : Set A)
  rw [← hs]
  exact hN ((QuotientGroup.eq_one_iff _).mp hx)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : Place F}

theorem LocalArc.range_g {w : Place E} {P : Prolong K ι v} {Q : Prolong K ι' w}
    (b : LocalArc P Q) :
    b.g.range = b.a.f.range.comap P.loc.galMap.toMonoidHom := by
  have hr : b.a.f.IsLocRep P.loc Q.loc b.g 1 :=
    fun x => congrArg (fun f => f.bar x) b.square
  ext σ
  simpa using (hr.mem_range_iff P.denseRange_loc Q.denseRange_loc b.continuous σ).symm

namespace Prolong

open Analysis.Langlands Langlands

theorem exists_arc_open_place (P : Prolong K ι v) (U : OpenSubgroup (AbsGal v.Comp)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι' : ClosureHom ℚ E)
      (w : Place E) (Q : Prolong K ι' w) (b : LocalArc P Q),
      b.a.k = 1 ∧ Q.pt = P.pt ∧ b.g.range = U := by
  obtain ⟨V, hV⟩ := exists_open_comap P.loc.galMap
    (P.loc.galMap.continuous.isClosedEmbedding P.galMap_loc_injective).isInducing U
  obtain ⟨E, _, f, hf, h⟩ := ClosureHom.exists_range V
  let := f.base.toAlgebra
  have : Module.Finite F E := hf
  have := NumberField.of_module_finite F E
  obtain ⟨w, Q, b, hb, q⟩ := LocalArc.exists_incl P f rfl
  refine ⟨E, inferInstance, inferInstance, _, w, Q, b, by rw [hb]; rfl, q, ?_⟩
  rw [b.range_g, hb]
  change f.range.comap _ = _
  rw [h, hV]

variable {v : FinPlace F}

theorem exists_arc_open (P : Prolong K ι v) (U : OpenSubgroup (AbsGal v.Comp)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι' : ClosureHom ℚ E)
      (w : FinPlace E) (Q : Prolong K ι' w) (b : LocalArc P Q),
      b.a.k = 1 ∧ Q.pt = P.pt ∧ b.g.range = U := by
  obtain ⟨E, _, _, ι', (w|w), Q, b, h⟩ := P.exists_arc_open_place U
  · exact ⟨E, inferInstance, inferInstance, ι', w, Q, b, h⟩
  · cases b.restrict

variable {L : Type} [NontriviallyNormedField L] [LocalFld L]

theorem exists_arc_hom (P : Prolong K ι v) (g : ClosureHom v.Comp L) (hg : Continuous g.base) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι' : ClosureHom ℚ E)
      (w : FinPlace E) (Q : Prolong K ι' w) (b : LocalArc P Q) (f : ClosureHom w.Comp L),
      b.a.k = 1 ∧ Q.pt = P.pt ∧ Continuous f.base ∧ Function.Surjective f.base ∧
        f.comp b.g = g := by
  have hf := g.base.finite_of_continuous_local hg
  obtain ⟨E, _, _, ι', w, Q, b, hb, hq, h⟩ := P.exists_arc_open (g.openRange hf)
  obtain ⟨f, he⟩ := b.g.exists_factor (b.g.base.finite_of_continuous_local b.continuous) g h.ge
  refine ⟨E, inferInstance, inferInstance, ι', w, Q, b, f, hb, hq, ?_, ?_, he⟩
  · let := normedAlgebraOfIsometry g.base (g.base.isometry_of_continuous_local hg)
    let := normedAlgebraOfIsometry b.g.base (b.g.base.isometry_of_continuous_local b.continuous)
    let t : w.Comp →ₐ[v.Comp] L :=
      { f.base with commutes' := fun x => congrArg (fun f => f.base x) he }
    have := LocalFld.finiteDimensional v.Comp w.Comp
    exact t.toLinearMap.continuous_of_finiteDimensional
  · obtain ⟨k, hk⟩ := g.exists_factor hf b.g h.le
    have hfk : f.comp k = .id L := g.comp_right_cancel hf (by
      rw [ClosureHom.comp_assoc, hk, he, ClosureHom.id_comp])
    exact fun x => ⟨k.base x, congrArg (fun f => f.base x) hfk⟩
