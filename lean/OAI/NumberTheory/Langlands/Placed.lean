module

public import OAI.NumberTheory.Langlands.GMMatrix
public import OAI.NumberTheory.Langlands.GM.Component
public import OAI.NumberTheory.Langlands.LAG.PolarForm

/-!
# Unitary position
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG Set
open scoped _root_.Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
def unitaryGrp : Subgroup (Gl n ℂ) := unitaryPart (MonoidHom.id _)

theorem mem_unitaryGrp' {x : Gl n ℂ} : x ∈ unitaryGrp n ↔ star x = x⁻¹ :=
  eq_inv_iff_mul_eq_one.symm

theorem mem_unitaryGrp {x : Gl n ℂ} : x ∈ unitaryGrp n ↔ x.valᴴ = x⁻¹.val :=
  mem_unitaryGrp'.trans Units.ext_iff

/-- A closed matrix group in unitary position. -/
structure Placed (G : Subgroup (Gl n ℂ)) : Prop where
  closed : ZClosed ℂ (G : Set (Gl n ℂ))
  dense : G ≤ zClosureGroup ℂ (G ⊓ unitaryGrp n)

theorem _root_.OAI.NumberTheory.Langlands.LAG.ZClosed.preimage_star {s : Set (Gl n ℂ)} (h : ZClosed ℂ s) :
    ZClosed ℂ (star ⁻¹' s) := by
  let e := Complex.conjAe.toRingEquiv
  have he (x : Gl n ℂ) (i j : n) : (glCongr e (star x)).val i j = x.val j i :=
    star_star _
  have hr : Regular ℂ (fun x : Gl n ℂ => glCongr e (star x)) := by
    rw [regular_gl_iff]
    simp only [← map_inv,← star_inv,he]
    exact ⟨fun _ _ => regular_id.units_val.matrix_elem _ _,
      fun _ _ => regular_id.inv.units_val.matrix_elem _ _⟩
  have hs : star ⁻¹' s = (fun x => glCongr e (star x)) ⁻¹' ((glCongr e) '' s) :=
    Set.ext fun x => ((glCongr e).injective.mem_set_image (a := star x) (s := s)).symm
  rw [hs]
  exact (h.glCongr e).preimage hr

variable {G : Subgroup (Gl n ℂ)}

theorem Placed.star_mem (p : Placed G) {x : Gl n ℂ} (hx : x ∈ G) : star x ∈ G :=
  zClosure_minimal (fun y (hy : y ∈ G ⊓ unitaryGrp n) => by
    change Star.star y ∈ G
    rw [mem_unitaryGrp'.mp hy.2]; exact G.inv_mem hy.1)
    p.closed.preimage_star (p.dense hx)

theorem unitary_compactForm : CompactForm (unitaryGrp n) :=
  (show CoordEmbedding ℂ (MonoidHom.id _) from CoordEmbedding.id).compactForm
    fun _ => ⟨_,rfl⟩

theorem compactForm_of_star (hc : ZClosed ℂ (G : Set (Gl n ℂ)))
    (hs : ∀ x ∈ G, star x ∈ G) :
    CompactForm ((unitaryGrp n).subgroupOf G) := by
  let : Affine ℂ G := hc.affine
  exact (CoordEmbedding.subgroup_subtype G).compactForm
    fun x => ⟨⟨_,hs _ x.property⟩,rfl⟩

theorem Placed.compactForm (p : Placed G) : CompactForm ((unitaryGrp n).subgroupOf G) :=
  compactForm_of_star p.closed fun _ hx => p.star_mem hx

theorem Placed.of_star (hc : ZClosed ℂ (G : Set (Gl n ℂ)))
    (hs : ∀ x ∈ G, star x ∈ G) : Placed G := by
  have h := zDense_subtype_iff.mp (compactForm_of_star hc hs).zDense
  refine ⟨hc, h.trans (zClosure_mono ?_)⟩
  exact image_subset_iff.mpr fun x hx => ⟨x.property,hx⟩

theorem Placed.mono (p : Placed G) {H : Subgroup (Gl n ℂ)}
    (h : H ≤ G) (h' : idComp ℂ G ≤ H) : Placed H := by
  have hd := dense_between p.closed h h' (fun _ hx => hx.1) p.dense
  exact ⟨zClosed_of_between p.closed h h',
    hd.trans (zClosure_mono (fun _ hx => ⟨hx.1,hx.2.2⟩))⟩

theorem Placed.id_comp (p : Placed G) : Placed (idComp ℂ G) :=
  p.mono idComp_le le_rfl

theorem Placed.changeGrp (p : Placed G) {x : Gl n ℂ} (hx : x ∈ unitaryGrp n) :
    Placed (GM.changeGrp G x) := by
  refine .of_star (p.closed.changeGrp x) ?_
  intro y hy
  have h := p.star_mem (mem_changeGrp.mp hy)
  simpa [star_mul, mem_unitaryGrp'.mp hx,mul_assoc] using h

theorem Placed.isCompact (p : Placed G) :
    IsCompact (↑(G ⊓ unitaryGrp n) : Set (Gl n ℂ)) :=
  unitary_compactForm.isCompact.inter_left p.closed.isClosed

open _root_.Representation

private theorem semisimple_of_unitary {K : Type*} [Group K]
    (X : FRep ℂ K) (b : Module.Basis n ℂ X) (p : Gl n ℂ)
    (h : ∀ g, p * (X.toMatrix b).toHomUnits g * p⁻¹ ∈ unitaryGrp n) :
    X.Semisimple := by
  let f := (MulAut.conj p).toMonoidHom.comp (X.toMatrix b).toHomUnits
  let Y : FRep ℂ K := .of (((Matrix.toLpLinAlgEquiv 2).toAlgHom.toMonoidHom).comp
    ((Units.coeHom _).comp f))
  have hy : Y.Semisimple := by
    constructor
    intro S
    let U : Submodule ℂ (EuclideanSpace ℂ n) := S.toSubmodule
    refine ⟨⟨Uᗮ, ?_⟩, Subrepresentation.isCompl_iff_isCompl.mpr U.isCompl_orthogonal⟩
    intro g x hx y hym
    change x ∈ Uᗮ at hx
    change inner ℂ y (Matrix.toEuclideanLin (f g).val x) = 0
    have hu : (f g).valᴴ = (f g)⁻¹.val := mem_unitaryGrp.mp (h g)
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hu, ← map_inv]
    exact hx _ (S.apply_mem_toSubmodule g⁻¹ hym)
  let i : X →ₗ[ℂ] EuclideanSpace ℂ n :=
    (WithLp.linearEquiv 2 ..).symm.toLinearMap.comp
      ((Matrix.toLin' p.val).comp b.equivFun.toLinearMap)
  have hi (x : X) : i x = WithLp.toLp 2 (p.val *ᵥ b.equivFun x) :=
    congrArg (WithLp.toLp 2) (Matrix.toLin'_apply _ _)
  refine hy.of_injective ⟨i,?_⟩ ?_
  · intro g
    refine LinearMap.ext fun x => ?_
    change i (X.ρ g x) =
      Matrix.toLpLin 2 2 (p.val * X.toMatrix b g * p⁻¹.val) (i x)
    rw [hi,hi, Matrix.toLpLin_apply, WithLp.ofLp_toLp, ← X.mulVec_toMatrix,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_assoc (_*_), Units.inv_mul, mul_one]
  · intro x y hxy
    change i x = i y at hxy
    rw [hi,hi] at hxy
    apply b.equivFun.injective
    simpa using congrArg (fun z => p⁻¹.val *ᵥ WithLp.ofLp z) hxy

theorem semisimple_compactForm {A : Type} [Group A] [Coord ℂ A] [RegularGroup ℂ A]
    [TopologicalSpace A] [CompatibleTopology ℂ A]
    {K : Subgroup A} (h : CompactForm K) {X : FRep ℂ A} (hx : X.Algebraic) :
    X.Semisimple := by
  have hd : ZDense ℂ (range K.subtype) := by
    change ZDense ℂ (K.subtype.range : Set A)
    rw [K.range_subtype]
    exact h.zDense
  apply (hx.semisimple_comp_iff hd).mp
  let b := Module.finBasis ℂ X
  let f := (X.toMatrix b).toHomUnits
  have hf : Regular ℂ f :=
    (regular_units_hom_iff f).mpr ((X.algebraic_iff_toMatrix b).mp hx)
  obtain ⟨p,hp⟩ := unitary_compactForm.conjugates (L := K.map f)
    (h.isCompact.image hf.continuous)
  exact semisimple_of_unitary _ b p (fun x => hp _ ⟨_,x.property,rfl⟩)

theorem Placed.algebraic (p : Placed G) {X : FRep ℂ G} (hx : X.Algebraic) :
    X.Semisimple :=
  semisimple_compactForm p.compactForm hx

theorem Placed.semisimple (p : Placed G) : (taut G).Semisimple :=
  p.algebraic (taut_algebraic G)

theorem coordEmbedding_lin :
    CoordEmbedding ℂ (Units.mapEquiv (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toMulEquiv) := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := n)
  let E := Units.mapEquiv e.toMulEquiv
  refine CoordEmbedding.of_leftInverse ?_ ?_ E.symm_apply_apply
  · exact (regular_units_hom_iff E.toMonoidHom).mpr
      (regular_id.units_val.linear e.toLinearMap)
  · exact (regular_units_hom_iff E.symm.toMonoidHom).mpr
      (regular_id.units_val.linear e.symm.toLinearMap)

theorem coordEmbedding_taut : CoordEmbedding ℂ (taut G).ρ.asGroupHom := by
  let f := Units.mapEquiv (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toMulEquiv
  have e : ⇑(taut G).ρ.asGroupHom = f ∘ G.subtype :=
    funext fun _ => Units.ext rfl
  rw [e]
  exact coordEmbedding_lin.comp (CoordEmbedding.subgroup_subtype G)

theorem exists_placed [CompactAPI] (hc : ZClosed ℂ (G : Set (Gl n ℂ)))
    (hs : (taut G).Semisimple) : ∃ x, Placed (changeGrp G x) := by
  let : Affine ℂ G := hc.affine
  obtain ⟨K,hk⟩ := CompactAPI.exists_form (G := G) ⟨taut G, hs, coordEmbedding_taut⟩
  obtain ⟨x,hx⟩ := unitary_compactForm.conjugates (L := K.map G.subtype)
    (hk.isCompact.image continuous_subtype_val)
  refine ⟨x,hc.changeGrp x,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  have h : Regular ℂ (fun y : G => x * y.val * x⁻¹) :=
    (regular_const.mul regular_subtype_val).mul regular_const
  have hmap : MapsTo (fun y : G => x * y.val * x⁻¹) K
      ((changeGrp G x ⊓ unitaryGrp n : Subgroup _) : Set (Gl n ℂ)) :=
    fun y hy => ⟨⟨y,y.property,rfl⟩,hx _ ⟨y,hy,rfl⟩⟩
  have hfg := h.mapsTo_zClosure hmap (hk.zDense.mem_zClosure ⟨g,hg⟩)
  exact hfg

end OAI.NumberTheory.Langlands.GM
