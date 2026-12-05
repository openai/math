module

public import OAI.Yamabe.Continuation.PrincipalCharts
public import OAI.Yamabe.Continuation.HomotopyInvariance
public import Mathlib.Topology.Homotopy.LocallyContractible
import OAI.Yamabe.Cohomology.CochainSheaf
import OAI.Yamabe.Cohomology.LocalQuasiIsomorphism

namespace OAI

/-! Checking cohomology isomorphisms locally over a base. -/

open Set Topology TopologicalSpace
open Yamabe.Cohomology.AlexanderSpanier

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

section
variable {D R : Type} [TopologicalSpace D] [TopologicalSpace R]

omit [TopologicalSpace B] in
/-- Check a restricted map using charts on the source and target. -/
public theorem cohomologyEquiv_in_box {q : Y → B} {U : Set B} {d : D → X} {r : R → Y}
    {f : X → Y} (dd : BundleChart (q ∘ f) U d) (rr : BundleChart q U r)
    {g : D → R} (hg : CohomologyEquiv g) (e : ∀ x, f (d x) = r (g x)) :
    CohomologyEquiv ((q ⁻¹' U).restrictPreimage f) := by
  have he : (q ⁻¹' U).restrictPreimage f = rr.equiv ∘ g ∘ dd.equiv.symm := by
    funext x
    obtain ⟨z,rfl⟩ := dd.equiv.surjective x
    rw [Function.comp_apply, Function.comp_apply, dd.equiv.symm_apply_apply]
    exact Subtype.ext (e z)
  exact he ▸ (cohomologyEquiv_homeomorph rr.equiv).comp
    (hg.comp (cohomologyEquiv_homeomorph dd.equiv.symm))

end

section descent
variable (f : C(X,Y)) (q : C(Y,B))

private def part (U : Set B) :
    C(↥(q.comp f ⁻¹' U), ↥(q ⁻¹' U)) :=
  ⟨(q ⁻¹' U).restrictPreimage f, f.continuous.restrictPreimage⟩

private def cut {U V : Set B} (e : V ⊆ U) :
    C(↥(q ⁻¹' V), ↥(q ⁻¹' U)) :=
  ContinuousMap.inclusion (preimage_mono e)

private noncomputable def sheet_map :
    ((cochainComplex.presheaf Y).push q).Map ((cochainComplex.presheaf X).push (q.comp f)) where
  onSections U := cochainComplex.pullbackHom (part f q U)
  comm {U V} e a :=
    (cochainComplex.pull_comp (part f q U) (cut (q.comp f) e) a).symm.trans
      (cochainComplex.pull_comp (cut q e) (part f q V) a)

private theorem cut_part {U V : Set B} (e : V ⊆ U) (a) :
    H.pull (part f q V) (H.pull (cut q e) a) =
      H.pull (cut (q.comp f) e) (H.pull (part f q U) a) :=
  (H.pull_comp _ _ _).symm.trans
    (H.pull_comp (part f q U) (cut (q.comp f) e) a)

private theorem cut_cut {U V W : Set B} (e : V ⊆ U) (h : W ⊆ V) (a) :
    H.pull (cut q h) (H.pull (cut q e) a) = H.pull (cut q (h.trans e)) a :=
  (H.pull_comp _ _ _).symm

variable (hl : ∀ x : B, ∀ U : Set B, IsOpen U → x ∈ U →
  ∃ V : Set B, V ∈ 𝓝 x ∧ V ⊆ U ∧ CohomologyEquiv (part f q V))
include hl

private theorem loc_injective (n : ℤ) (U : Opens B) (a)
    (ha : (cochainComplex ↥(q ⁻¹' ↑U)).ClassHasDegree n a)
    (h0 : H.pull (part f q U) a = 0) (x : B) (hx : x ∈ U) :
    ∃ W : Opens B, x ∈ W ∧ ∃ e : W ≤ U, H.pull (cut q e) a = 0 := by
  obtain ⟨V,hv,e,hs⟩ := hl x U U.isOpen hx
  have : H.pull (cut q e) a = 0 := by
    refine hs.pull_injective (ha.H_pull _) ((cochainComplex _).classHasDegree_zero _) ?_
    rw [cut_part, h0, map_zero, map_zero]
  obtain ⟨W,h,ho,hx'⟩ := mem_nhds_iff.mp hv
  refine ⟨⟨W,ho⟩,hx',h.trans e,?_⟩
  exact (cut_cut q e h a).symm.trans (by rw [this,map_zero])

private theorem loc_surjective (n : ℤ) (U : Opens B) (b)
    (hb : (cochainComplex ↥(q.comp f ⁻¹' ↑U)).ClassHasDegree n b) (x : B) (hx : x ∈ U) :
    ∃ W : Opens B, x ∈ W ∧ ∃ e : W ≤ U,
      ∃ a, H.pull (part f q W) a = H.pull (cut (q.comp f) e) b := by
  obtain ⟨V,hv,e,hs⟩ := hl x U U.isOpen hx
  obtain ⟨a,_,he⟩ := hs.pull_surjective (hb.H_pull (cut (q.comp f) e))
  obtain ⟨W,h,ho,hx'⟩ := mem_nhds_iff.mp hv
  refine ⟨⟨W,ho⟩,hx',h.trans e,H.pull (cut q h) a,?_⟩
  exact (cut_part f q h a).trans
    ((congrArg (H.pull (cut (q.comp f) h)) he).trans (cut_cut _ _ _ _))

omit hl in
private theorem runtime (hi : (sheet_map f q).QuasiIso) : CohomologyEquiv f := by
  have h : CohomologyEquiv (part f q univ) := (cohomologyEquiv_iff _).mpr (hi ⊤)
  let eX := (Homeomorph.Set.univ X).symm
  let eY := Homeomorph.Set.univ Y
  exact (cohomologyEquiv_homeomorph eY).comp (h.comp (cohomologyEquiv_homeomorph eX))

end descent

section
variable [MetrizableSpace X] [MetrizableSpace Y]

/-- Local test over any common base. The test neighborhoods need not be open. -/
public theorem cohomologyEquiv_local {f : X → Y} (hf : Continuous f) {q : Y → B}
    (hq : Continuous q)
    (hl : ∀ x : B, ∀ U : Set B, IsOpen U → x ∈ U →
      ∃ V : Set B, V ∈ 𝓝 x ∧ V ⊆ U ∧ CohomologyEquiv ((q ⁻¹' V).restrictPreimage f)) :
    CohomologyEquiv f := by
  let F : C(X,Y) := ⟨f,hf⟩
  let Q : C(Y,B) := ⟨q,hq⟩
  apply runtime F Q
  exact (sheet_map F Q).iso_of_loc
    ((cochainComplex.presheaf_flabby Y).push Q)
    ((cochainComplex.presheaf_flabby X).push (Q.comp F))
    ((cochainComplex.presheaf_safe Y).push Q)
    ((cochainComplex.presheaf_safe X).push (Q.comp F))
    (loc_injective F Q hl) (loc_surjective F Q hl)

/-- Local test over the target. -/
public theorem cohomologyEquiv_target {f : X → Y} (hf : Continuous f)
    (hl : ∀ y : Y, ∀ U : Set Y, IsOpen U → y ∈ U →
      ∃ V : Set Y, V ∈ 𝓝 y ∧ V ⊆ U ∧ CohomologyEquiv (V.restrictPreimage f)) :
    CohomologyEquiv f := cohomologyEquiv_local hf continuous_id hl

end

public theorem cohomologyEquiv_target_box {D : Type} [TopologicalSpace D] {f : X → Y}
    {V : Set Y} {d : D → X} (dd : BundleChart f V d) {g : D → V} (hg : CohomologyEquiv g)
    (e : ∀ x, f (d x) = (g x).val) :
    CohomologyEquiv (V.restrictPreimage f) := by
  have rr : BundleChart id V Subtype.val := BundleChart.val
  exact cohomologyEquiv_in_box (f := f) (q := id) dd rr hg e

private theorem cohomologyEquiv_between (hx : Acyclic X) (hy : Acyclic Y)
    {f : X → Y} (hf : Continuous f) : CohomologyEquiv f :=
  CohomologyEquiv.right (g := fun _ => ()) hx hy hf

/-- Product step for our model of the based mapping group. -/
public theorem acyclic_prod (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] [StronglyLocallyContractibleSpace X]
    (hx : Acyclic X) (hy : Acyclic Y) : Acyclic (X × Y) := by
  suffices CohomologyEquiv (Prod.fst : X × Y → X) from this.acyclic_iff.mpr hx
  apply cohomologyEquiv_target continuous_fst
  intro x U ho h
  obtain ⟨V,⟨hv,hc⟩,hs⟩ := (contractible_basis x).mem_iff.mp (ho.mem_nhds h)
  refine ⟨V,hv,hs,?_⟩

  have dd : BundleChart (D := V × Y) (Prod.fst : X × Y → X) V (Prod.map Subtype.val id) :=
    ⟨IsEmbedding.subtypeVal.prodMap .id, by
      apply Subset.antisymm
      · rintro _ ⟨⟨x,_⟩,rfl⟩; exact x.property
      · exact fun z hz => ⟨(⟨z.1,hz⟩, z.2), rfl⟩⟩
  exact cohomologyEquiv_target_box dd (cohomologyEquiv_between
    ((cohomologyEquiv_snd_contractible V Y).acyclic_iff.mpr hy)
    (acyclic_contractible V) continuous_fst) (fun _ => rfl)

end Yamabe.Continuation.RationalCohomology

end OAI
