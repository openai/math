module

public import OAI.Yamabe.Continuation.PrincipalCharts
public import OAI.Yamabe.Continuation.LocalMetrizability
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import OAI.Yamabe.Continuation.LocalComparison

namespace OAI

/-! The associated bundle with fiber a second topological group. -/

open Set Topology TopologicalSpace Function

set_option autoImplicit false

public section
namespace Yamabe.Continuation.RationalCohomology.Principal
variable {G X B T : Type} [TopologicalSpace G] [Group G] [TopologicalSpace X]
  [TopologicalSpace B] [TopologicalSpace T] [Group T]
  (P : Principal G X B) (i : G →ₜ* T)

@[expose] def assocSetoid : Setoid (X × T) where
  r a b := ∃ g, P.act g a.1 = b.1 ∧ b.2 * i g = a.2
  iseqv := {
    refl a := ⟨1,P.one _,by simp⟩
    symm := by
      rintro a b ⟨g,e,h⟩
      exact ⟨g⁻¹, by rw [← e, ← P.mul, inv_mul_cancel, P.one],
        by rw [← h, map_inv, mul_inv_cancel_right]⟩
    trans := by
      rintro a b c ⟨g,e,h⟩ ⟨k,e',h'⟩
      exact ⟨k*g, by rw [P.mul,e,e'], by rw [map_mul, ← mul_assoc,h',h]⟩
  }

/-- Associated bundle: `(X × T) / G`, diagonal action via `i` on the right. -/
@[expose] def AssociatedBundle : Type := Quotient (P.assocSetoid i)

instance : TopologicalSpace (P.AssociatedBundle i) :=
  (inferInstance : TopologicalSpace (Quotient (P.assocSetoid i)))

@[expose] def associatedClass : X × T → P.AssociatedBundle i := Quotient.mk _

theorem mk_quot : IsQuotientMap (P.associatedClass i) :=
  isQuotientMap_quotient_mk' (s := P.assocSetoid i)

theorem mk_eq (a b) : P.associatedClass i a = P.associatedClass i b ↔
    ∃ g, P.act g a.1 = b.1 ∧ b.2 * i g = a.2 :=
  Quotient.eq

theorem mk_act (g : G) (x : X) (t : T) :
    P.associatedClass i (P.act g x,t) = P.associatedClass i (x,t * i g) :=
  ((P.mk_eq i _ _).mpr ⟨g,rfl,rfl⟩).symm

@[expose] def project : P.AssociatedBundle i → B :=
  Quotient.lift (fun a => P.p a.1)
    (fun _ _ ⟨g,h,_⟩ => (P.orbit _ _).mpr ⟨g,h⟩)

theorem project_mk (a) : P.project i (P.associatedClass i a) = P.p a.1 := rfl

theorem project_cont : Continuous (P.project i) :=
  (P.mk_quot i).continuous_iff.mpr (P.cont.comp continuous_fst)

theorem project_split : HasLocalSections (P.project i) :=
  Sections.desc (g := fun x => P.associatedClass i (x,1))
    P.split ((P.mk_quot i).continuous.comp (continuous_id.prodMk continuous_const))

instance : SMul T (P.AssociatedBundle i) where
  smul t := Quotient.lift (fun a => P.associatedClass i (a.1,t*a.2))
    (fun _ _ ⟨g,h,e⟩ => (P.mk_eq i _ _).mpr
      ⟨g,h,(mul_assoc _ _ _).trans (congrArg (t*·) e)⟩)

theorem smul_mk (t) (a) :
    t • P.associatedClass i a = P.associatedClass i (a.1,t*a.2) := rfl

instance : MulAction T (P.AssociatedBundle i) where
  one_smul a := by
    obtain ⟨b,rfl⟩ := (P.mk_quot i).surjective a
    rw [smul_mk, one_mul]
  mul_smul t u a := by
    obtain ⟨b,rfl⟩ := (P.mk_quot i).surjective a
    rw [smul_mk, smul_mk, smul_mk, mul_assoc]

theorem mk_fixed (x : X) : Injective (fun t => P.associatedClass i (x,t)) := by
  intro t u h
  obtain ⟨g,e,h⟩ := (P.mk_eq i _ _).mp h
  have g1 := P.free x (e.trans (P.one _).symm)
  subst g
  simpa using h.symm

theorem associatedBundle_free (a : P.AssociatedBundle i) : Injective (fun t : T => t • a) := by
  obtain ⟨b,rfl⟩ := (P.mk_quot i).surjective a
  intro t u h
  exact mul_right_cancel (P.mk_fixed i b.1 h)

theorem associatedBundle_orbit (a b : P.AssociatedBundle i) :
    P.project i a = P.project i b ↔ ∃ t : T, t • b = a := by
  obtain ⟨⟨x,t⟩,rfl⟩ := (P.mk_quot i).surjective b
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; rfl⟩
  obtain ⟨⟨y,u⟩,rfl⟩ := (P.mk_quot i).surjective a
  obtain ⟨g,rfl⟩ := (P.orbit x y).mp h.symm
  exact ⟨u * i g / t, by rw [smul_mk, div_mul_cancel, mk_act]⟩

section
variable [IsTopologicalGroup T]

theorem mk_open : IsOpenMap (P.associatedClass i) := by
  intro S hs
  apply (P.mk_quot i).isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro a ⟨b,hb,e⟩
  obtain ⟨g,hg,h⟩ := (P.mk_eq i _ _).mp e.symm
  let r (z : X × T) := (P.act g z.1, z.2 / i g)
  have cr : Continuous r :=
    (P.act_cont continuous_const continuous_fst).prodMk (continuous_snd.div' continuous_const)
  refine ⟨r ⁻¹' S, ?_, hs.preimage cr, ?_⟩
  · exact fun z hz => ⟨r z,hz,(P.mk_act i _ _ _).trans (by rw [div_mul_cancel])⟩
  · have : r a = b := Prod.ext hg (by change a.2 / _ = _; rw [← h, mul_div_cancel_right])
    exact show r a ∈ S by rwa [this]

instance : ContinuousSMul T (P.AssociatedBundle i) := by
  constructor
  have q : IsQuotientMap (Prod.map (@id T) (P.associatedClass i)) :=
    (IsOpenMap.id.prodMap (P.mk_open i)).isQuotientMap
      (continuous_id.prodMap (P.mk_quot i).continuous)
      (surjective_id.prodMap (P.mk_quot i).surjective)
  exact q.continuous_iff.mpr ((P.mk_quot i).continuous.comp
    (continuous_snd.fst.prodMk (continuous_fst.mul continuous_snd.snd)))

/-- The associated bundle is locally a product, by applying the
principal frame and absorbing the group coordinate. -/
theorem associatedBundle_frame {U : Set B} (ho : IsOpen U)
    (s : C(U,X)) (hs : ∀ u, P.p (s u) = u.val) :
    BundleChart (P.project i) U (fun z : U × T => P.associatedClass i (s z.1,z.2)) := by
  let f (z : U × T) := P.associatedClass i (s z.1,z.2)
  have hf (z) : P.project i (f z) = z.1.val := hs z.1
  have of' : IsOpenMap f := by
    let shear (z : (U × G) × T) := (z.1.1,z.2 * i z.1.2)
    have c : Continuous shear :=
      continuous_fst.fst.prodMk (continuous_snd.mul (i.continuous.comp continuous_fst.snd))
    refine IsOpenMap.of_comp c (fun ⟨u,t⟩ => ⟨((u,1),t), by simp [shear]⟩) ?_
    rw [show f ∘ shear =
      P.associatedClass i ∘ Prod.map (fun z => P.act z.2 (s z.1)) id from
      funext fun _ => (P.mk_act i ..).symm]
    exact (P.mk_open i).comp
      (((P.frame s hs).oe P.cont ho).isOpenMap.prodMap IsOpenMap.id)
  have inj : Injective f := by
    rintro ⟨u,t⟩ ⟨v,t'⟩ e
    have : u = v := Subtype.ext ((hf _).symm.trans
      ((congrArg (P.project i) e).trans (hf _)))
    subst v
    exact Prod.ext rfl (P.mk_fixed i (s u) e)

  have cont : Continuous f :=
    (P.mk_quot i).continuous.comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap cont inj of').isEmbedding,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact show P.project i (f z) ∈ U by rw [hf]; exact z.1.property
  · intro a ha
    obtain ⟨⟨x,t⟩,rfl⟩ := (P.mk_quot i).surjective a
    obtain ⟨⟨u,g⟩,rfl⟩ := (P.frame s hs).exists_eq (show P.p x ∈ U from ha)
    exact ⟨(u,t * i g),(P.mk_act i ..).symm⟩

theorem mk_split : HasLocalSections (P.associatedClass i) := by
  refine Sections.intro fun a => ?_
  obtain ⟨U,ho,ha,s,hs⟩ := P.split (P.project i a)
  have hf := P.associatedBundle_frame i ho s hs
  exact ⟨_,_,_,hf.oe (P.project_cont i) ho,hf.exists_eq ha,_,
    (s.continuous.comp continuous_fst).prodMk continuous_snd,fun _ => rfl⟩

instance [MetrizableSpace B] [MetrizableSpace T] :
    MetrizableSpace (P.AssociatedBundle i) := by
  apply met_of_base (P.project_cont i)
  intro b
  obtain ⟨U,ho,hb,s,hs⟩ := P.split b
  exact ⟨U,ho,hb,(P.associatedBundle_frame i ho s hs).equiv.symm.isEmbedding.metrizableSpace⟩

end

/-- When `i` is locally split, divide first by its kernel. -/
@[expose] def kernel [IsTopologicalGroup T] (hi : HasLocalSections i) :
    Principal i.ker X (P.AssociatedBundle i) where
  p x := P.associatedClass i (x,1)
  cont := (P.mk_quot i).continuous.comp (continuous_id.prodMk continuous_const)
  split := by
    refine Sections.desc (g := fun z : X × G => P.act z.2 z.1) ?_
      (P.act_cont continuous_snd continuous_fst)
    rw [show (fun x => P.associatedClass i (x,1)) ∘ (fun z : X × G => P.act z.2 z.1) =
      P.associatedClass i ∘ Prod.map id i from funext fun z =>
        (P.mk_act i ..).trans (by rw [one_mul]; rfl)]
    exact Sections.comp (P.mk_split i) (Sections.with_prod hi)
  act g := P.act g
  action := P.act_cont (continuous_subtype_val.comp continuous_fst) continuous_snd
  one := P.one
  mul _ _ := P.mul _ _
  free x := fun _ _ h => Subtype.ext (P.free x h)
  orbit x y := by
    rw [P.mk_eq]
    constructor
    · rintro ⟨g,h,hg⟩
      exact ⟨⟨g,show i g = 1 by simpa using hg⟩,h⟩
    · rintro ⟨g,h⟩
      exact ⟨g,h,(one_mul _).trans g.property⟩
  track x g hx hy :=
    IsEmbedding.subtypeVal.continuous_iff.mpr (P.track x _ hx hy)

variable {Y : Type} [TopologicalSpace Y] [Group Y]
  (q : T →ₜ* Y) (h : ∀ g, q (i g) = 1)

/-- If `i` lands in the kernel of `q`, the associated bundle maps to the second base `Y`. -/
@[expose] def second (h : ∀ g, q (i g) = 1) : P.AssociatedBundle i → Y :=
  Quotient.lift (fun b => q b.2)
    (fun _ _ ⟨g,_,e⟩ => by rw [← e, map_mul, h, mul_one])

theorem second_cont : Continuous (P.second i q h) :=
  (P.mk_quot i).continuous_iff.mpr (q.continuous.comp continuous_snd)

/-- Trivialization of a continuous homomorphism by a local section. -/
theorem hom_box [IsTopologicalGroup T] {V : Set Y}
    (s : C(V,T)) (hs : ∀ v, q (s v) = v.val) :
    BundleChart q V (fun z : V × q.ker => s z.1 * z.2.val) := by
  let f (z : V × q.ker) := s z.1 * z.2.val
  have hf (z) : q (f z) = z.1.val := by
    unfold f
    rw [map_mul, hs, show q z.2.val = 1 from z.2.property, mul_one]
  let p := V.restrictPreimage q
  have cp : Continuous p := q.continuous.restrictPreimage
  let g x : q.ker := ⟨(s (p x))⁻¹ * x.val, by
    change q _ = 1
    rw [map_mul, map_inv, hs]
    exact inv_mul_cancel _⟩

  have cg : Continuous g :=
    ((s.continuous.comp cp).inv.mul continuous_subtype_val).subtype_mk _
  have hm (z) : q (f z) ∈ V := by rw [hf]; exact z.1.property
  refine BundleChart.of_inverse ((s.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) hm _ (cp.prodMk cg) ?_
    (fun x => mul_inv_cancel_left _ _)
  intro z
  have e : p ⟨f z,hm z⟩ = z.1 := Subtype.ext (hf z)
  refine Prod.ext e (Subtype.ext ?_)
  change (s (p ⟨f z,hm z⟩))⁻¹ * (s z.1 * z.2.val) = z.2.val
  rw [e, inv_mul_cancel_left]

end Yamabe.Continuation.RationalCohomology.Principal
end

end OAI

namespace OAI

/-!
# Comparing via the associated bundle

Given a principal `G`-bundle `X → B` with contractible total space,
another model `q : T → Y` (a locally split topological group homomorphism)
with contractible total space and AS-acyclic base, and a continuous
homomorphism `G → ker q` which is a homotopy equivalence,
we show that `B` too is AS-acyclic.

The associated space `W = (X × T)/G` maps both to `B` and to `Y`.
* `W → B` induces an isomorphism: locally a product with `T`.
* For `W → Y` work locally over `Y`, say over `V` with section of `q`.
  Compare with `X × V → V`: a map `X × V → W|V` is induced by
  `X × V → X × T` along this section. This comparison is an isomorphism
  too: test it locally over `B`. There it is, in suitable charts, just
  the given homotopy equivalence times identities.

The locality here uses stalk comparison for flabby complexes, via `cohomologyEquiv_local`.
-/

open Set Topology TopologicalSpace
open scoped ContinuousMap

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology.Principal

variable {G X B T Y : Type} [TopologicalSpace G] [Group G] [TopologicalSpace X]
  [TopologicalSpace B] [TopologicalSpace T] [Group T] [IsTopologicalGroup T]
  [TopologicalSpace Y] [Group Y]
  (P : Principal G X B) (i : G →ₜ* T) (q : T →ₜ* Y) (h : ∀ g, q (i g) = 1)

private theorem left_chart {V : Type} [TopologicalSpace V]
    {U : Set B} (s : C(U,X)) (hs : ∀ u, P.p (s u) = u.val) :
    BundleChart (P.p ∘ Prod.fst) U
      (fun z : U × V × G => (P.act z.2.2 (s z.1), z.2.1)) := by
  have box := P.frame s hs
  constructor
  · let e := (Homeomorph.prodCongr (Homeomorph.refl U)
      (Homeomorph.prodComm V G)).trans (Homeomorph.prodAssoc U G V).symm
    exact (box.emb.prodMap IsEmbedding.id).comp e.isEmbedding
  · apply Subset.antisymm
    · rintro _ ⟨⟨u,v,g⟩,rfl⟩; exact box.mem (u,g)
    · rintro ⟨x,v⟩ hx
      obtain ⟨⟨u,g⟩,e⟩ := box.exists_eq (show P.p x ∈ U from hx)
      exact ⟨(u,v,g),Prod.ext e rfl⟩

private theorem right_chart {V : Set Y} (t : C(V,T)) (ht : ∀ v, q (t v) = v.val)
    {U : Set B} (ho : IsOpen U) (s : C(U,X)) (hs : ∀ u, P.p (s u) = u.val) :
    ∃ r : U × V × q.ker → ↥(P.second i q h ⁻¹' V),
      BundleChart (P.project i ∘ Subtype.val) U r ∧
      ∀ z, (r z).val = P.associatedClass i (s z.1, t z.2.1 * z.2.2.val) := by

  let k (z : V × q.ker) := t z.1 * z.2.val
  let w (z : U × T) := P.associatedClass i (s z.1,z.2)
  have bk : BundleChart q V k := hom_box q t ht
  have bw : BundleChart (P.project i) U w := P.associatedBundle_frame i ho s hs
  refine ⟨fun z => ⟨w (z.1,k z.2),bk.mem z.2⟩,?_,fun _ => rfl⟩
  constructor
  · exact IsEmbedding.subtypeVal.of_comp_iff.mp
      (bw.emb.comp (IsEmbedding.id.prodMap bk.emb))
  · apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩; exact bw.mem (z.1,k z.2)
    · rintro ⟨a,ha⟩ hu
      obtain ⟨⟨u,b⟩,rfl⟩ := bw.exists_eq (show P.project i a ∈ U from hu)
      obtain ⟨z,rfl⟩ := bk.exists_eq (show q b ∈ V from ha)
      exact ⟨(u,z),rfl⟩

variable [MetrizableSpace X] [MetrizableSpace B] [MetrizableSpace T] [MetrizableSpace Y]
  [ContractibleSpace X]

private theorem over_section (e : G ≃ₕ q.ker) (he : ∀ g, (e g).val = i g)
    {V : Set Y} (t : C(V,T)) (ht : ∀ v, q (t v) = v.val) :
    CohomologyEquiv (V.restrictPreimage (P.second i q h)) := by
  let f (z : X × V) : ↥(P.second i q h ⁻¹' V) :=
    ⟨P.associatedClass i (z.1,t z.2), show q (t z.2) ∈ V by rw [ht]; exact z.2.property⟩
  have hf : Continuous f :=
    ((P.mk_quot i).continuous.comp
      (continuous_fst.prodMk (t.continuous.comp continuous_snd))).subtype_mk _
  have eq : V.restrictPreimage (P.second i q h) ∘ f = Prod.snd :=
    funext fun z => Subtype.ext (ht z.2)
  refine CohomologyEquiv.left (f := f) (by rw [eq]; exact cohomologyEquiv_snd_contractible _ _)
    ?_ (P.second_cont i q h).restrictPreimage
  -- Test the comparison map locally over the *other* base.
  refine cohomologyEquiv_local hf ((P.project_cont i).comp continuous_subtype_val) ?_
  intro b W ho hb
  obtain ⟨U,ou,bu,sub,s,hs⟩ := Sections.small P.split ho hb
  refine ⟨U,ou.mem_nhds bu,sub,?_⟩
  obtain ⟨r,rr,hr⟩ := P.right_chart i q h t ht ou s hs

  have hg : CohomologyEquiv (fun z : U × V × G => (z.1,z.2.1,e z.2.2)) :=
    cohomologyEquiv_homotopyEquiv ((ContinuousMap.HomotopyEquiv.refl U).prodCongr
      ((ContinuousMap.HomotopyEquiv.refl V).prodCongr e))
  refine cohomologyEquiv_in_box (q := P.project i ∘ Subtype.val) (f := f)
    (P.left_chart s hs) rr hg ?_
  rintro ⟨u,v,g⟩
  refine Subtype.ext ((P.mk_act i g (s u) (t v)).trans ?_)
  rw [hr,he]

include P in
public theorem acyclic_via_model [ContractibleSpace T]
    (h : ∀ g, q (i g) = 1) (hq : HasLocalSections q) (hy : Acyclic Y)
    (e : G ≃ₕ q.ker) (he : ∀ g, (e g).val = i g) :
    Acyclic B := by
  have first : CohomologyEquiv (P.project i) := by
    refine cohomologyEquiv_target (P.project_cont i) ?_
    intro b W ho hb
    obtain ⟨U,ou,bu,sub,s,hs⟩ := Sections.small P.split ho hb
    exact ⟨U,ou.mem_nhds bu,sub,cohomologyEquiv_target_box (P.associatedBundle_frame i ou s hs)
      (cohomologyEquiv_fst_contractible _ _) (fun z => hs z.1)⟩
  have snd : CohomologyEquiv (P.second i q h) := by
    refine cohomologyEquiv_target (P.second_cont i q h) ?_
    intro y W ho hy
    obtain ⟨V,ov,yv,sub,t,ht⟩ := Sections.small hq ho hy
    exact ⟨V,ov.mem_nhds yv,sub,P.over_section i q h e he t ht⟩
  exact first.acyclic_iff.mp (snd.acyclic_iff.mpr hy)

end Yamabe.Continuation.RationalCohomology.Principal

end OAI
