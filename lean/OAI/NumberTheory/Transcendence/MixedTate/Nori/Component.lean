module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Probing
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
import OAI.NumberTheory.Transcendence.Geo.Proj.ProjectiveClopen
import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-! # Connected components for H⁰ and H¹ -/

open AlgebraicGeometry TopologicalSpace CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell

open ConnectedComponents

public theorem finite_cc (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (ConnectedComponents X) := by
  obtain ⟨g,hg⟩ := (surjective_coe (α := X)).hasRightInverse
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  refine Finite.of_injective
    (fun i => (⟨_,irreducibleComponent_mem_irreducibleComponents (g i)⟩ : irreducibleComponents X))
    (fun i j h => ?_)
  have he : irreducibleComponent (g i) = irreducibleComponent (g j) := congrArg Subtype.val h
  rw [← hg i, ← hg j, coe_eq_coe']
  have hi : IsIrreducible (irreducibleComponent (g j)) :=
    (irreducibleComponent_mem_irreducibleComponents (g j)).1
  exact hi.isConnected.isPreconnected.subset_connectedComponent
    mem_irreducibleComponent (by rw [← he]; exact mem_irreducibleComponent)

variable [QConnectivity]


variable (X : SchFT qbar) [Smooth X.π] [IsQuasiProjective X.π]

set_option backward.isDefEq.respectTransparency false in
lemma by_components :
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → SchFT qbar) (e : ∀ i, Y i ⟶ X),
      (∀ i, GoodTarget (Y i)) ∧
      (∀ n, Injective (fun z i => pullB qfiber ℚ n (singleMap (e i)) z)) ∧
      (∀ {Z : SchFT qbar} (g : ∀ i, Y i ⟶ Z), ∃ f : X ⟶ Z, ∀ i, e i ≫ f = g i) := by
  have := finite_cc X.X
  let I := ConnectedComponents X.X
  have : T1Space I := by
    refine ⟨fun i => isQuotientMap_coe.isClosed_preimage.mp ?_⟩
    obtain ⟨x,rfl⟩ := surjective_coe i
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  let U (i : I) : X.X.Opens :=
    ⟨_,(isOpen_discrete {i}).preimage continuous_coe⟩
  have cov (x : X.X) : ∃ i, x ∈ U i := ⟨_,rfl⟩
  let Y i := X.openSub (U i)
  let e i : Y i ⟶ X := X.openImm (U i)
  have op (i) : IsOpenImmersion (e i).hom := by dsimp [e]; infer_instance
  refine ⟨I, inferInstance,Y,e,fun i => ⟨?_,?_,?_⟩,?_,?_⟩
  · rw [← (e i).over]; infer_instance
  · rw [← (e i).over]
    have := IsQuasiProjective.of_isImmersion (e i).hom
    exact IsQuasiProjective.comp _ _
  · obtain ⟨x,rfl⟩ := surjective_coe i
    apply (QConnectivity.anal _).mp
    change ConnectedSpace ↥(mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton, ← isConnected_iff_connectedSpace]
    exact isConnected_connectedComponent
  · intro n
    refine (bijective_pullS_single_of_sigma ℚ (SFT.anFunctor qfiber) e ?_ n).1
    let f i := (e i).pt (s := qfiber)
    have op' i : Topology.IsOpenEmbedding (f i) := (e i).isOpenEmbedding_pt qfiber
    have ran i x : x ∈ Set.range (f i) ↔ mk x.val.support = i := by
      rw [show f i = (e i).pt from rfl, SFT.Hom.mem_range_analytic_pt]
      change _ ∈ Set.range (U i).ι ↔ _
      rw [Scheme.Opens.range_ι]
      rfl
    change IsHomeomorph (fun a : Σ i, (Y i).pt qfiber => f a.1 a.2)
    refine ⟨continuous_sigma_iff.mpr fun i => (op' i).continuous,
      isOpenMap_sigma.mpr fun i => (op' i).isOpenMap,?_,?_⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      obtain rfl := ((ran i _).mp ⟨x,h⟩).symm.trans ((ran j _).mp ⟨y,rfl⟩)
      change f i x = f i y at h
      rw [(op' i).injective h]
    · intro x
      obtain ⟨y,hy⟩ := (ran _ x).mpr rfl
      exact ⟨⟨_,y⟩,hy⟩
  · intro Z g
    obtain ⟨f,h⟩ := Scheme.exists_glue_disjoint U cov
      (fun x _ _ hi hj => Eq.trans (Eq.symm hi) hj) (fun i => (g i).hom)
    refine ⟨⟨f,?_⟩, fun i => SFT.Hom.ext (h i)⟩
    let c := X.X.openCoverOfIsOpenCover U (top_unique fun x _ => Opens.mem_iSup.mpr (cov x))
    apply c.hom_ext
    intro i
    change (U i).ι ≫ f ≫ _ = _
    rw [← Category.assoc, h, (g i).over]
    exact (e i).over.symm

open Betti

public lemma section_detects_zero (z)
    (h : ∀ f : sections X, pullB qfiber ℚ 0 (singleMap f) z = 0) : z = 0 := by
  obtain ⟨_,_,Y,e,g,inj,_⟩ := by_components X
  refine inj 0 (funext fun i => (singleB ..).injective ?_)
  have := (g i).conn
  obtain ⟨f⟩ := (g i).point
  obtain ⟨a,ha⟩ := constClass_bijective.2
    (singleB qfiber ℚ 0 _ (pullB qfiber ℚ 0 (singleMap (e i)) z))
  have h0 : a = 0 := by
    have := good_base.conn
    have := h (f ≫ e i)
    apply constClass_injective (X := (SFT.base _).pt qfiber)
    rw [map_zero, ← pullH_constClass _ (f.an qfiber), ha, ← singleB_pullB]
    rw [singleMap_comp,pullB,pullS_comp_apply] at this
    rw [pullB,pullB,this,map_zero]
  simpa [h0] using ha.symm

omit [QConnectivity] in
public lemma subsingleton_coOne_base : Subsingleton (coOne (single (SFT.base _))) :=
  have := cohom_vanish_discrete (X := (SFT.base _).pt qfiber) ℚ (show (1:ℤ) ≠ 0 by decide)
  (singleB ..).injective.subsingleton

public lemma good_detects_push (u : hmOne (single X))
    (h : ∀ {U}, GoodTarget U → ∀ f : X ⟶ U, pushOne (singleMap f) u = 0) : u = 0 := by
  classical
  obtain ⟨I,_,Y,e,g,inj,glue⟩ := by_components X
  let := Fintype.ofFinite I
  let x i := (g i).point.some
  let a i j : Y j ⟶ Y i :=
    if hij : j = i then eqToHom (congrArg Y hij) else (Y j).toBase ≫ x i
  choose r hr using fun i => glue (a i)
  ext z
  let c i := pullOne (singleMap (e i)) z
  have : z = ∑ i, pullOne (singleMap (r i)) (c i) := by
    refine inj 1 (funext fun i => ?_)
    dsimp only
    rw [map_sum, Finset.sum_eq_single i]
    · rw [pullOne,pullB,← pullS_comp_apply,← singleMap_comp,hr]
      simp [a,c]
    · intro j _ hji
      rw [pullOne,pullB,← pullS_comp_apply,← singleMap_comp,hr]
      unfold a
      rw [dite_eq_right (Ne.symm hji), singleMap_comp, pullS_comp_apply]
      have hz : pullOne (singleMap (x j)) (c j) = 0 :=
        subsingleton_coOne_base.elim ..
      rw [pullOne,pullB] at hz
      rw [hz,map_zero]
    · simp
  rw [this,map_sum]
  exact Finset.sum_eq_zero fun i _ => DFunLike.congr_fun (h (g i) (r i)) _

end OAI.NumberTheory.Transcendence.MixedTate
