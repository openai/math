module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Mark
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Geometry of curves -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

section Dimension

open TopologicalSpace Set

variable {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]


variable [JacobsonSpace T]

lemma finite_closed_curve [NoetherianSpace T] (hd : topologicalKrullDim T = 1)
    {F : Set T} (h : IsClosed F) (hne : F ≠ univ) :
    F.Finite ∧ F ⊆ closedPoints T := by
  have atom {Z : Set T} (hz : IsClosed Z) (hir : IsIrreducible Z)
      (hne : Z ≠ univ) : Z.Finite ∧ Z ⊆ closedPoints T := by
    obtain ⟨x,hx,c⟩ := nonempty_inter_closedPoints hir.nonempty hz.isLocallyClosed
    let a : IrreducibleCloseds T := ⟨Z, hir, hz⟩
    let b : IrreducibleCloseds T := ⟨{x}, isIrreducible_singleton, c⟩
    have m : IsMin a := by
      let c : IrreducibleCloseds T := ⟨univ, (irreducibleSpace_def T).1 inferInstance, isClosed_univ⟩
      exact (Order.krullDim_le_one_iff.mp hd.le a).resolve_right fun mx =>
        hne (eq_univ_of_univ_subset (show c ≤ a from mx (subset_univ _)))
    have hz : Z ⊆ {x} := m (show b ≤ a from singleton_subset_iff.mpr hx)
    exact ⟨(finite_singleton x).subset hz, hz.trans (singleton_subset_iff.mpr c)⟩
  obtain ⟨s,hs,hz,hi,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible h
  have pieces (Z) (hm : Z ∈ s) :=
    atom (hz Z hm) (hi Z hm) (fun e => hne <| eq_univ_of_univ_subset (e ▸ subset_sUnion_of_mem hm))
  exact ⟨hs.sUnion (fun _ hm => (pieces _ hm).1), sUnion_subset (fun _ hm => (pieces _ hm).2)⟩

omit [IrreducibleSpace T] in
lemma infinite_closed_curve (hd : topologicalKrullDim T = 1) : (closedPoints T).Infinite := by
  intro hf
  have := JacobsonSpace.discreteTopology hf
  have h : topologicalKrullDim T ≤ 0 := topologicalKrullDim_zero_of_discreteTopology T
  rw [hd] at h
  exact not_le_of_gt (by decide) h

end Dimension

variable [QConnectivity] [QDimension] {U X : SchFT qbar}

namespace IsCurve

omit [QDimension] in
lemma connected (h : IsCurve X) : ConnectedSpace X.X :=
  (QConnectivity.anal X).mpr h.conn

lemma irred (h : IsCurve X) : IrreducibleSpace X.X := by
  have := h.smooth
  have := h.connected
  exact QDimension.irred X

lemma krull (h : IsCurve X) : topologicalKrullDim X.X = 1 := by
  have := h.smooth
  have := h.connected
  exact QDimension.dim X h.dim

lemma infinite_sections (h : IsCurve X) : Infinite (SFT.base (Sp qbar) ⟶ X) := by
  have := LocallyOfFiniteType.jacobsonSpace X.π
  have := (infinite_closed_curve h.krull).to_subtype
  exact Infinite.of_injective _ (SFT.sectionClosed X).symm.injective


omit [QConnectivity] [QDimension] in
lemma rdim_open (j : U ⟶ X) [IsOpenImmersion j.hom] [Smooth X.π] (x : U.X) :
    U.π.rdim x = X.π.rdim (j.hom x) := by
  rw [← j.over, Scheme.Hom.rdim_comp, j.hom.rdim_of_etale, zero_add]

lemma of_open (h : IsCurve X) (j : U ⟶ X) [IsOpenImmersion j.hom] [Nonempty U.X] : IsCurve U := by
  have := h.smooth
  have := h.irred
  have := j.hom.isOpenEmbedding.irreducibleSpace
  exact ⟨by rw [← j.over]; infer_instance, fun x => (rdim_open j x).trans (h.dim _),
    (QConnectivity.anal U).mp inferInstance⟩

omit [QDimension] in
lemma of_dominantOpen (h : IsCurve U) (j : U ⟶ X) [IsOpenImmersion j.hom]
    [IsDominant j.hom] [Smooth X.π] : IsCurve X := by
  have := h.connected
  have hx : ConnectedSpace X.X := by
    rw [connectedSpace_iff_univ, ← j.hom.denseRange.closure_range]
    exact (isConnected_range j.hom.continuous).closure
  refine ⟨inferInstance, fun x => ?_, (QConnectivity.anal X).mp hx⟩
  let y : U.X := Classical.ofNonempty
  exact (X.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x _).trans
    ((rdim_open j y).symm.trans (h.dim y))

lemma finite_closed (h : IsCurve X) {F : Set X.X} (hc : IsClosed F) (hne : F ≠ Set.univ) :
    F.Finite ∧ F ⊆ closedPoints X.X := by
  have := h.irred
  have := LocallyOfFiniteType.jacobsonSpace X.π
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  have : AlgebraicGeometry.IsNoetherian X.X := ⟨⟩
  exact finite_closed_curve h.krull hc hne

end IsCurve

open Set

variable {I : Type} [Finite I]

lemma IsCompactCurve.exists_boundary (h : IsCompactCurve X) (j : U ⟶ X)
    [IsOpenImmersion j.hom] [Nonempty U.X] :
    ∃ (I : Type) (_ : Finite I) (d : I → (SFT.base (Sp qbar) ⟶ X)), IsCurveCap d j := by
  let F := (range j.hom)ᶜ
  obtain ⟨hf,hc⟩ := h.finite_closed j.hom.isOpenEmbedding.isOpen_range.isClosed_compl
    (compl_ne_univ.mpr (range_nonempty _))
  let d (i : F) := (SFT.sectionClosed X).symm ⟨i, hc i.prop⟩
  have val (i : F) (x : Sp qbar) : (d i).hom x = i := by
    obtain rfl := Subsingleton.elim x (IsLocalRing.closedPoint qbar)
    rw [← SFT.sectionClosed_val]
    simp only [d, Equiv.apply_symm_apply]
  have inj : Function.Injective d := by
    intro i k he
    exact Subtype.ext (by rw [← val i (Classical.ofNonempty), he, val])

  have : Finite F := hf
  refine ⟨F, inferInstance, d, h.of_open j, h, SFT.closed_mark inj,
    inferInstance, compl_injective ?_⟩
  rw [compl_compl, SFT.range_markMap]
  change F = _
  apply Subset.antisymm
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Classical.ofNonempty, val ⟨x,hx⟩ _⟩
  · rw [iUnion_subset_iff]
    rintro i _ ⟨x,rfl⟩
    rw [val]
    exact i.prop

lemma IsCompactCurve.cap_of_pair (h : IsCompactCurve X)
    {d : I → (SFT.base (Sp qbar) ⟶ X)} {j : U ⟶ X}
    (p : SFT.TruePair (SFT.markMap d) j) : IsCurveCap d j := by
  have := p.openImm
  have := h.infinite_sections
  obtain ⟨f,hf⟩ := (finite_range d).exists_notMem
  have z : f.hom (Classical.ofNonempty) ∈ range j.hom := by
    rw [p.range, SFT.range_markMap]
    intro he
    obtain ⟨i,x,hx⟩ := mem_iUnion.mp he
    exact hf ⟨i, SFT.section_inj _ _ hx⟩
  have : Nonempty U.X := ⟨z.choose⟩
  exact ⟨h.of_open j, h, p⟩

lemma IsCompactCurve.cut (h : IsCompactCurve X)
    {d : I → (SFT.base (Sp qbar) ⟶ X)} (inj : Function.Injective d) :
    ∃ (U : SchFT qbar) (j : U ⟶ X), IsCurveCap d j := by
  have := SFT.closed_mark inj
  exact ⟨_, _, h.cap_of_pair ((SFT.markMap d).truePair_offImm)⟩

namespace IsCurveCap

variable {d : I → (SFT.base (Sp qbar) ⟶ X)} {j : U ⟶ X}
    (h : IsCurveCap d j)

include h

omit [QConnectivity] [QDimension] in
lemma qp : IsQuasiProjective U.π := by
  rw [← j.over]
  have := h.compact.projective
  have := h.pair.openImm
  have : QuasiCompact j.hom := by infer_instance
  have := IsProjective.isQuasiProjective X.π
  have := IsQuasiProjective.of_isImmersion j.hom
  infer_instance

omit [QConnectivity] [QDimension] in
lemma inj : Function.Injective d :=
  SFT.inj_mark_of_closed d h.pair.closed

lemma complement {J : Type} [Finite J] {p : J → (SFT.base (Sp qbar) ⟶ U)}
    (hp : Function.Injective p) :
    ∃ (V : SchFT qbar) (k : V ⟶ X) (q : I → (SFT.base (Sp qbar) ⟶ V)),
      IsCurveCap (fun z => p z ≫ j) k ∧ Function.Injective q ∧
      ∀ i, q i ≫ k = d i := by
  have := h.pair.openImm
  have mono : Mono j := ⟨fun _ _ he =>
    SFT.Hom.ext ((cancel_mono j.hom).mp (congrArg SFT.Hom.hom he))⟩
  obtain ⟨V,k,hk⟩ := h.compact.cut (d := fun z => p z ≫ j)
    (fun _ _ he => hp ((cancel_mono j).mp he))
  have := hk.pair.openImm
  have ineq (z) (i) : p z ≫ j ≠ d i := by
    intro he
    let x : Sp qbar := Classical.ofNonempty
    have hh : (d i).hom x ∈ range j.hom := he ▸ mem_range_self _
    rw [h.pair.range, SFT.range_markMap] at hh
    exact hh (mem_iUnion.mpr ⟨i,mem_range_self _⟩)
  have lift (i) : ∃ q, q ≫ k = d i := by
    have sub : range (d i).hom ⊆ range k.hom := by
      rw [hk.pair.range, SFT.range_markMap]
      rintro _ ⟨x,rfl⟩ he
      obtain ⟨z,y,hy⟩ := mem_iUnion.mp he
      exact ineq z i (SFT.section_inj _ _ hy)
    refine ⟨⟨IsOpenImmersion.lift k.hom (d i).hom sub, ?_⟩,
      SFT.Hom.ext (IsOpenImmersion.lift_fac ..)⟩
    rw [← k.over, ← Category.assoc, IsOpenImmersion.lift_fac, (d i).over]
  choose q hq using lift
  exact ⟨V,k,q,hk,fun _ _ he => h.inj (by rw [← hq, ← hq, he]),hq⟩

end IsCurveCap
end OAI.NumberTheory.Transcendence.MixedTate
