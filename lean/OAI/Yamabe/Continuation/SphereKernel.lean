module

public import OAI.Yamabe.Continuation.CubeEquivalence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
public import OAI.Yamabe.Continuation.PathFibration
public import OAI.Yamabe.Continuation.SphereCover
public import OAI.Yamabe.Continuation.LocalSplitting
import OAI.Yamabe.Continuation.CubeLifting
import OAI.Yamabe.Continuation.LocalContractibility

namespace OAI

/-! A cubical model for pinned maps out of the four-sphere. -/

public section
noncomputable section

namespace Yamabe.Continuation.RationalCohomology.RelativeMap

open Topology Set unitInterval

private abbrev Box := ((ℝ × ℝ) × ℝ) × ℝ

private theorem axial :
    ∃ f : ℝ → I, IsOpenEmbedding f ∧ range f = ({0, 1} : Set I)ᶜ := by
  let e : OpenPartialHomeomorph ℝ ℝ := .univBall (1/2) (1/2)
  have es : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have he : IsOpenEmbedding e := e.isOpenEmbedding es
  have er : range e = Ioo 0 1 := by
    rw [← image_univ, ← es, e.image_source_eq_target]
    dsimp [e]
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), Real.ball_eq_Ioo]
    norm_num
  have hei (x : ℝ) : e x ∈ I :=
    Ioo_subset_Icc_self (er ▸ mem_range_self x)
  let f (x : ℝ) : I := ⟨e x, hei x⟩
  have hf : range f = Subtype.val ⁻¹' Ioo 0 1 :=
    (Subtype.val_injective.preimage_image (range f)).symm.trans (by rw [← range_comp, ← er]; rfl)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · exact IsEmbedding.of_comp (he.continuous.subtype_mk _) continuous_subtype_val he.isEmbedding
  · rw [hf]
    exact isOpen_Ioo.preimage continuous_subtype_val
  · rw [hf]
    ext x
    change (0 : I) < x ∧ x < (1 : I) ↔ ¬(x = 0 ∨ x = 1)
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right (show 0 ≤ x from x.2.1),
      and_iff_right (show x ≤ 1 from x.2.2), ne_comm, not_or]

/-- Stereographic projection and a product chart on the cube interior
give the equivalence of pinned mapping spaces by collapse to the sphere. -/
theorem sphere {X : Type*} [TopologicalSpace X] (x : X)
    (hX : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
    (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    Nonempty (BasedMap x G ≃ₜ* RelativeMap side4 G) := by
  obtain ⟨s⟩ := hX
  let k : Box ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    .ofFinrankEq (by simp [Box, Module.finrank_prod])
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  let j := (stereographic' 4 (s x)).symm
  have js : j.source = univ := stereographic'_target _
  have jr : range j = {s x}ᶜ := by
    rw [← image_univ, ← js, j.image_source_eq_target]
    exact stereographic'_source _
  obtain ⟨f, hf, fr⟩ := axial
  have : CompactSpace X := s.symm.compactSpace
  have : T2Space X := s.isEmbedding.t2Space
  refine collapse_open (((hf.prodMap hf).prodMap hf).prodMap hf)
    ((s.symm.isOpenEmbedding.comp (j.isOpenEmbedding js)).comp
      k.toHomeomorph.isOpenEmbedding) ?_ ?_ ?_ G
  · rw [range_prodMap, range_prodMap, range_prodMap, fr]
    ext p
    simp only [side4, side3, side, mem_prod, mem_compl_iff, mem_ofPred_eq, not_or]
  · rw [range_comp, k.toHomeomorph.surjective.range_eq, image_univ, range_comp, jr]
    rw [s.symm.image_eq_preimage_symm]
    ext u
    exact not_congr s.injective.eq_iff
  · exact ⟨0, Or.inr (Or.inl rfl)⟩

end Yamabe.Continuation.RationalCohomology.RelativeMap

end
end
end OAI

namespace OAI

/-!
# Based maps from a four-sphere as kernels

For a compact group covered by three 3-spheres and a circle, its fourfold
loop group can be witnessed as the kernel of a locally split map from a
contractible total space to a base made from triple loops of 3-spheres.
In applications `R` describes rational acyclicity.
-/

namespace Yamabe.Continuation.RationalCohomology

open TopologicalSpace Topology

variable {R : ∀ (X : Type), [TopologicalSpace X] → Prop}

private def OnModel (R : ∀ (X : Type), [TopologicalSpace X] → Prop)
    (H : Type) [TopologicalSpace H] [Group H] : Prop :=
  ∃ (E Y : Type) (_ : TopologicalSpace E) (_ : Group E)
    (_ : IsTopologicalGroup E) (_ : TopologicalSpace Y) (_ : Group Y)
    (_ : IsTopologicalGroup Y) (_ : MetrizableSpace E) (_ : MetrizableSpace Y)
    (p : E →ₜ* Y), HasLocalSections p ∧ Nonempty (H ≃ₜ* p.ker) ∧
    StronglyLocallyContractibleSpace Y ∧ ContractibleSpace E ∧ R Y

private theorem model_congr {H H' : Type} [TopologicalSpace H] [Group H]
    [TopologicalSpace H'] [Group H'] (e : Nonempty (H ≃ₜ* H')) :
    OnModel R H' → OnModel R H := by
  rintro ⟨E, Y, t, g, c, t', g', c', m, m', p, s, ⟨f⟩, h⟩
  exact ⟨E, Y, t, g, c, t', g', c', m, m', p, s, ⟨e.some.trans f⟩, h⟩

variable {H : Type} [TopologicalSpace H] [Group H]

private theorem model_contractible [IsTopologicalGroup H] [MetrizableSpace H]
    [ContractibleSpace H] (unit : R Unit) : OnModel R H := by
  refine ⟨H, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 1,
    fun _ => ⟨_, isOpen_univ, trivial, ContinuousMap.const _ (1 : H), fun _ => rfl⟩,
    ⟨{ toFun := fun x => ⟨x, rfl⟩
       invFun := Subtype.val
       map_mul' := fun _ _ => rfl }⟩,
    ?_, inferInstance, unit⟩
  exact .of_bases (p := fun _ (_ : Unit) => True) (s := fun x _ => {x})
    (fun x => by rw [nhds_discrete]; exact Filter.hasBasis_pure x)
    (fun x _ _ => by infer_instance)

private theorem model_loop [IsTopologicalGroup H] [MetrizableSpace H]
    [StronglyLocallyContractibleSpace H] (a : R (pathComponent (1 : H))) :
    OnModel R (Loop H) := by
  let p : BasedPath H →ₜ* Subgroup.pathComponentOne H :=
    { toFun := fun x => ⟨BasedPath.endpoint x, ⟨{ x.val with
        source' := x.eq_one_on _ (by simp)
        target' := rfl }⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := BasedPath.endpoint.continuous.subtype_mk _ }
  refine ⟨_, Subgroup.pathComponentOne H, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (inferInstance : MetrizableSpace (pathComponent (1 : H))), p, ?_, ?_,
    (IsOpen.pathComponent _).stronglyLocallyContractibleSpace, inferInstance, a⟩
  · intro g
    obtain ⟨U, u, m, s, h⟩ := BasedPath.exists_local_section g.val g.property
    exact ⟨_, u.preimage continuous_subtype_val, m, s.comp
      ⟨fun x => ⟨x.val.val, x.property⟩, by fun_prop⟩, fun x => Subtype.ext (h _)⟩
  · have e : p.ker = (BasedPath.endpoint (G := H)).ker := by
      ext x
      change p x = 1 ↔ _
      rw [Subtype.ext_iff]
      rfl
    rw [e]
    exact ⟨Loop.equivKer⟩

private theorem model_prod (prod : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [MetrizableSpace X] [MetrizableSpace Y] [StronglyLocallyContractibleSpace X],
      R X → R Y → R (X × Y))
    {K : Type} [TopologicalSpace K] [Group K] :
    OnModel R H → OnModel R K → OnModel R (H × K) := by
  rintro ⟨E, X, _, _, _, _, _, _, _, _, p, s, ⟨e⟩, l, c, h⟩
    ⟨F, Y, _, _, _, _, _, _, _, _, q, t, ⟨f⟩, l', c', k⟩
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, p.prodMap q, ?_, ?_,
    inferInstance, inferInstance, prod _ _ h k⟩
  · rintro ⟨x, y⟩
    obtain ⟨u, o, m, a, ha⟩ := s x
    obtain ⟨v, o', m', b, hb⟩ := t y
    exact ⟨_, o.prod o', ⟨m, m'⟩,
      ⟨fun z => (a ⟨z.1.1, z.2.1⟩, b ⟨z.1.2, z.2.2⟩), by fun_prop⟩,
      fun _ => Prod.ext (ha _) (hb _)⟩
  · let g : H × K ≃ₜ* p.ker × q.ker :=
      { e.toMulEquiv.prodCongr f.toMulEquiv with
        continuous_toFun := e.continuous.prodMap f.continuous
        continuous_invFun := e.symm.continuous.prodMap f.symm.continuous }
    have test (z : E × F) :
        z ∈ (p.prodMap q).ker ↔ z.1 ∈ p.ker ∧ z.2 ∈ q.ker :=
      Prod.ext_iff
    refine ⟨g.trans {
      toFun := fun x => ⟨(x.1.1, x.2.1), (test _).mpr ⟨x.1.2, x.2.2⟩⟩
      invFun := fun y =>
        (⟨y.1.1, ((test _).mp y.2).1⟩, ⟨y.1.2, ((test _).mp y.2).2⟩)
      map_mul' := fun _ _ => rfl }⟩

/-- A locally split model for the group of based maps from a four-sphere. -/
public theorem BasedMap.model (R : ∀ (X : Type), [TopologicalSpace X] → Prop) (unit : R Unit)
    (prod : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [MetrizableSpace X] [MetrizableSpace Y] [StronglyLocallyContractibleSpace X],
      R X → R Y → R (X × Y))
    (loop : ∀ (A : Type) [TopologicalSpace A] [Group A] [IsTopologicalGroup A],
      Nonempty (A ≃ₜ sphereEucl 3) → R (pathComponent (1 : Loop (Loop (Loop A)))))
    {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [T2Space G]
    (x : X) (hX : Nonempty (X ≃ₜ sphereEucl 4)) (hG : SphericalCover G) :
    ∃ (E Y : Type) (_ : TopologicalSpace E) (_ : Group E)
      (_ : IsTopologicalGroup E) (_ : TopologicalSpace Y) (_ : Group Y)
      (_ : IsTopologicalGroup Y) (_ : MetrizableSpace E) (_ : MetrizableSpace Y)
      (p : E →ₜ* Y), HasLocalSections p ∧ Nonempty (BasedMap x G ≃ₜ* p.ker) ∧
      StronglyLocallyContractibleSpace Y ∧ ContractibleSpace E ∧ R Y := by
  change OnModel R (BasedMap x G)
  apply model_congr (RelativeMap.sphere x hX G)
  obtain ⟨A, T, _, _, _, _, _, _, p, s, k, u, v⟩ := hG
  have := slc_sphere u
  have := u.some.symm.compactSpace
  have := u.some.isEmbedding.metrizableSpace
  have := v.some.symm.compactSpace
  have := v.some.isEmbedding.metrizableSpace
  have := RelativeMap.circle v
  have a := model_congr (RelativeMap.cube A) (model_loop (loop A u))
  apply model_congr ⟨(RelativeMap.finite_cover p s k).some.symm⟩
  iterate 3
    refine model_congr (RelativeMap.prod _ _ _) (model_prod prod a ?_)
  exact model_contractible unit

end Yamabe.Continuation.RationalCohomology

end OAI
