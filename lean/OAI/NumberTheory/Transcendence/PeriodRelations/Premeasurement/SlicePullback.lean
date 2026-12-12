module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamGeometry
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Geo.Ncf.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedCube
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.PD.Equations
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Arcs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSlice
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCompactify

/-! Port for Premeasurement, from:
* `One/M/Fam/Slice`
* `One/M/Fam/Compactify`
* `One/M/Fam/TameConstruction`
-/

section

/-! # Pullback of slices of a tame family -/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Orchard.Slice

variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

variable {F : Farm ζ} {G : Orchard F} {T T' : Scheme.{0}} {u : T' ⟶ T}
variable {d : T ⟶ Sp k₀} {d' : T' ⟶ Sp k₀}
variable {Y : SFT T} {Y' : SFT T'}

@[expose] def baseChange (A : G.Slice d Y) (a : SFT.Cart u Y' Y) (ov : u ≫ d = d') : G.Slice d' Y' where
  g := A.g.comp ⟨u.an ov, u.continuous_an _⟩
  map := a.hom ≫ A.map
  over := by rw [Category.assoc,A.over,a.pb.w_assoc,ov]
  bij t := by
    rw [show (a.hom ≫ A.map).pt = (A.map.pt ∘ a.hom.pt : _ → G.S.X.pt ℂ) from
      funext (Scheme.pt.pt_comp _ _)]
    exact (A.bij (u.an ov t)).comp (a.pb.bijOn_pt t.val)
  closed := by
    refine MorphismProperty.of_isPullback (f := prod.map u (𝟙 _)) (f' := a.hom) ?_ A.closed
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_prod_fst_with_id u F.X.X).flip
    · rw [prod.lift_fst, prod.lift_fst]; exact a.pb
    · apply prod.hom_ext <;> simp
  smooth := MorphismProperty.of_isPullback a.pb A.smooth
  dim x := by have := A.smooth; rw [Scheme.Hom.rdim_baseChange a.pb, A.dim]
  snc := by
    simpa [Scheme.IdealSheafData.comap_comp] using A.snc.baseChange a.pb

lemma baseChange_g (A : G.Slice d Y) (a : SFT.Cart u Y' Y) (ov : u ≫ d = d') :
    (A.baseChange a ov).g = A.g.comp ⟨u.an ov, u.continuous_an _⟩ := rfl

lemma baseChange_map (A : G.Slice d Y) (a : SFT.Cart u Y' Y) (ov : u ≫ d = d') :
    (A.baseChange a ov).map = a.hom ≫ A.map := rfl

lemma baseChange_p (A : G.Slice d Y) (a : SFT.Cart u Y' Y) (ov : u ≫ d = d') :
    (A.baseChange a ov).p = a.hom ≫ A.p :=
  Category.assoc ..

lemma baseChange_D (A : G.Slice d Y) (a : SFT.Cart u Y' Y) (ov : u ≫ d = d') (i) :
    (A.baseChange a ov).D i = (A.D i).comap a.hom := by
  rw [D, D, baseChange_p, Scheme.IdealSheafData.comap_comp]

lemma IsCube.baseChange
    {K : Cube (Fin F.n) ⥤ SFT T} {K' : Cube (Fin F.n) ⥤ SFT T'}
    {A : G.Slice d (K.obj Cube.empty)} (h : A.IsCube K) (a : SFT.CartNat u K' K) (ov : u ≫ d = d') :
    (A.baseChange (a.app Cube.empty) ov).IsCube K' where
  cartesian ab ac bd cd ha hd :=
    SFT.Cart.isPullback (h.cartesian ab ac bd cd ha hd)
      (a.comm ab) (a.comm ac) (a.comm bd) (a.comm cd)
  closed f := MorphismProperty.of_isPullback (a.comm f).pb (h.closed f)
  range i := by
    rw [baseChange_D, Scheme.IdealSheafData.support_comap]
    change Set.range _ = (a.app Cube.empty).hom ⁻¹' (A.D i).support
    rw [← h.range]
    simpa using Scheme.image_preimage_eq_of_isPullback
      (a.comm (Cube.stop (.one i))).pb Set.univ

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Orchard.Slice

end
end
end

section

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation

open NcfBase

variable {S U X : Scheme.{0}} {D : S.IdealSheafData} {κ : Type}
    {k₀ : Type} [Field k₀] [CharZero k₀]
    {u : U ⟶ S} [IsOpenImmersion u]

/-- Extend the ordinary family of closed subschemes of X. -/
theorem compactify [Resolution] {s : S ⟶ Sp k₀} [IsProjective s]
    (h : NcfBase s D) (ord : D.support.compl = u.opensRange)
    (x : X ⟶ Sp k₀) [IsProjective x]
    {Y : SFT U} (p : Y.X ⟶ X)
    {d : U ⟶ Sp k₀} (hd : u ≫ s = d)
    {e : p ≫ x = Y.π ≫ d} (closed : IsClosedImmersion (pullback.lift _ _ e))
    {B : κ → Y.X.IdealSheafData} (snc : Y.π.SNC B) :
    ∃ A : Extension s D u Y p B, A.g ≫ x = A.Z.π ≫ s := by
  let j := pullback.lift _ _ e ≫ boxMap x u hd
  let f := pullback.snd x s ≫ s
  have : IsOpenImmersion (boxMap x u hd) :=
    MorphismProperty.of_isPullback (boxPB ..).flip inferInstance
  have : IsImmersion j := by unfold j; infer_instance
  have js : j ≫ pullback.snd _ _ = Y.π ≫ u := by
    unfold j; rw [Category.assoc,boxMap_snd,pullback.lift_snd_assoc]
  have : IsProjective (pullback.snd x s) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback ..) inferInstance
  have : IsQuasiProjective f := IsProjective.isQuasiProjective _
  have : Smooth s := h.snc.smooth
  obtain ⟨M,q,hq,E,he,sncM⟩ := Resolution.resolveExt j f B (by
    unfold f; rw [← Category.assoc,js,Category.assoc]
    exact snc.postcomp _)
  have : IsProper (pullback.snd x d) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback ..) (IsProjective.isProper x)
  have : IsProper Y.π := by rw [← pullback.lift_snd _ _ e]; infer_instance
  have := hq.projective
  have := IsProjective.isProper (q ≫ pullback.snd _ _)
  have pb : IsPullback M.j Y.π (q ≫ pullback.snd _ _) u :=
    isPullback_of_dense_open M.dense (by
      rw [← Category.assoc, hq.comm]
      exact js)
  have em : (q ≫ pullback.snd _ _) ≫ s = M.π := (Category.assoc ..).trans hq.over
  rw [← em] at sncM
  obtain ⟨m,ncf⟩ := h.promote ord pb sncM
    (by rw [funext he]; exact snc) M.irreducible M.range
  have : IsSFT (q ≫ pullback.snd _ _) := {}
  refine ⟨{
    Z := ⟨M.Y,q ≫ pullback.snd _ _⟩
    projective := IsProjective.comp _ _
    n := M.n
    m := m
    V := M.V
    E := E
    ncf := ncf
    j := ⟨M.j,pb⟩
    comap := he
    g := q ≫ pullback.fst _ _
    comm := show M.j ≫ q ≫ pullback.fst _ _ = p by
      rw [← Category.assoc, hq.comm]
      simp [j,pullback.lift_fst] }, ?_⟩
  change (q ≫ pullback.fst _ _) ≫ x = (q ≫ pullback.snd _ _) ≫ s
  rw [Category.assoc q,pullback.condition,Category.assoc q]

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation

end
end
end

section

/-!
# Construction of the tame family and its measuring curves

Here we assemble the proof. From `Arc` we have the tame family,
together with recipes giving slice and cusp equations. Applying
`Compactify` we get the normal crossings cube and can adorn it
with the remaining data (simplex boundary beacon, cusp witness,
comparison slice on the ordinary locus).
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

open MumfordTate.M hiding Farm
open CuspBase

namespace Cultivation.Recipe

open Scheme.Hom

variable {F : Farm ζ} {G : Orchard F} (R : Recipe G)

/-! ## Comparison with a proper model on the affine line

Suppose Y' maps to X, extending the map on the ordinary locus
(where it matches the naive family).
-/

section affine

open Scheme.pt

variable {Y' : SchFT k₀[X]} {p : Y'.X ⟶ F.X.X} (ov : p ≫ F.X.π = Y'.π ≫ Sp.map C)

lemma map_zero (y : Y'.X) (hy : y ∈ zeroFiber Y') :
    CuspBase.map F.X p ov y = CuspBase.zero F.X (p y) := by
  let z := Y'.X.ptRes y
  have ez : z.support = y := by simp [z]
  have hv : (Y'.π.pt z).toRingHom X = 0 := by
    rw [← Sp.eval_raw, ← not_not (a := _ = 0), ← Ne.eq_def, eval_ne_zero_iff,
      Sp.raw_unit_iff,support_pt,ez]
    exact not_not.mpr hy
  suffices h : (CuspBase.map F.X p ov).pt z = (CuspBase.zero F.X).pt (p.pt z) by
    simpa only [support_pt,ez] using congrArg Scheme.pt.support h
  apply (IsPullback.of_hasPullback F.X.π (Sp.map C)).pt_ext
  · simp only [← pt_comp,CuspBase.map,CuspBase.zero,Category.assoc,pullback.lift_fst,Category.comp_id]
  · rw [← pt_comp, CuspBase.map, pullback.lift_snd, ← pt_comp (CuspBase.zero F.X),
      CuspBase.zero, pullback.lift_snd, ← pt_comp, ← Category.assoc, ov,
      Category.assoc, pt_comp, ← Sp.map_comp, Sp.map_pt]
    refine (Sp.pt_toRingHom _).symm.trans (congrArg Sp.pt ?_)
    ext <;> simp [hv]

lemma cover (y : Y'.X) (hy : y ∈ zeroFiber Y')
    (hz : ¬IsUnit (R.H (CuspBase.map F.X p ov y))) :
    ∃ i, (p ≫ R.x) y ∉ PSpace.chart i := by
  by_contra! hall
  apply hz
  rw [map_zero ov y hy, ← isUnit_rawMap, R.center,isUnit_rawMap, Finset.prod_apply]
  exact Finset.prod_induction _ _ (fun _ _ ↦ IsUnit.mul) isUnit_one (fun i _ ↦ (PSpace.isUnit_X ..).mpr (hall i))

abbrev inc : (pullback F.X.π (ordBase R.L)) ⟶ Space F.X :=
  boxMap _ _ rfl

abbrev embed : R.Y.X ⟶ (pullback F.X.π (ordBase R.L)) :=
  pullback.lift R.slice.p R.Y.π R.eqn.choose

variable (a : SFT.Cart R.L.ordAff R.Y Y') (comm : a.hom ≫ p = R.slice.p)

include comm

lemma eq_map : a.hom ≫ CuspBase.map F.X p ov = R.embed ≫ R.inc := by
  apply pullback.hom_ext <;>
    simp [CuspBase.map,inc,embed,comm,a.pb.w,pullback.lift_fst,pullback.lift_snd,
      pullback.lift_snd_assoc]

lemma image (dense : DenseRange a.hom) (y : Y'.X) :
    ¬ IsUnit (R.H (CuspBase.map F.X p ov y)) := by
  obtain ⟨_,i,h⟩ := R.reg.exists_isHypersurface
  rw [← h.mem_support_iff]
  refine closure_minimal ?_ (i.ker.support.isClosed.preimage (CuspBase.map F.X p ov).continuous) (dense y)
  rintro _ ⟨z,rfl⟩
  rw [Set.mem_preimage,← comp_apply,R.eq_map ov a comm,SetLike.mem_coe,h.mem_support_iff,
    comp_apply,← isUnit_rawMap]
  exact R.eqn.choose_spec.nonunit _

lemma bij (dense : DenseRange a.hom) (t : (Sp k₀[X]).pt ℂ) (ht : t.toRingHom R.L.d ≠ 0) :
    Set.BijOn (CuspBase.map F.X p ov).pt {y | Y'.π.pt y = t}
      {z | ((pullback.snd _ _) : Space F.X ⟶ _).pt z = t ∧ ¬IsUnit (R.H z.support)} := by
  obtain ⟨s,rfl⟩ := lift_ordAff_pt t ht
  have pb : IsPullback R.inc (pullback.snd _ _) (pullback.snd _ _) R.L.ordAff :=
    boxPB ..
  have res := a.pb.bijOn_pt s
  refine ⟨fun y hy ↦ ⟨?_,?_⟩, ?_, ?_⟩
  · rwa [← pt_comp,CuspBase.map,pullback.lift_snd]
  · rw [support_pt]
    exact R.image ov a comm dense _
  · intro y hy z hz he
    obtain ⟨y,_,rfl⟩ := res.2.2 hy
    obtain ⟨z,_,rfl⟩ := res.2.2 hz
    rw [← pt_comp, ← pt_comp,R.eq_map ov a comm] at he
    have : IsClosedImmersion R.embed := R.eqn.choose_spec.closed
    have : IsOpenImmersion R.inc := MorphismProperty.of_isPullback pb.flip inferInstance
    exact congrArg _ ((R.embed ≫ R.inc).pt_injective he)
  · rintro z ⟨hz,v⟩
    obtain ⟨z,hz',rfl⟩ := (pb.bijOn_pt s).2.2 hz
    obtain ⟨y,rfl⟩ : z ∈ Set.range R.embed.pt := by
      apply (R.eqn.choose_spec.mem_range_pt_iff _).mpr
      rw [← eval_pt, ← not_ne_iff, eval_ne_zero_iff]
      exact v
    refine ⟨a.hom.pt y, res.1 ?_, ?_⟩
    · simpa only [Set.mem_ofPred, ← pt_comp, embed,pullback.lift_snd] using hz'
    · rw [← pt_comp, ← pt_comp,R.eq_map ov a comm]

end affine

/-! ## Compactification -/

abbrev Model :=
  NcfBase.Extension R.L.s R.L.D R.L.ord R.Y R.slice.p R.slice.D

def Model.Over (M : R.Model) : Prop := M.g ≫ F.X.π = M.Z.π ≫ R.L.s

lemma exists_model [Resolution] [CharZero k₀] : ∃ M : R.Model, Model.Over R M :=
  compactify R.L.base R.ord F.X.π R.slice.p
    (by rw [← R.L.ordAff_inc,Category.assoc,R.L.aff.over])
    R.eqn.choose_spec.closed R.slice.snc

namespace Model

open SFT

variable {R} (M : R.Model)

abbrev line : NcfLine (Cube (Fin F.n)) (Fin M.n) k₀ where
  toLineGeometry := R.L
  F := M.Z.closedCube M.E
  m := M.m
  V j i := (M.V i).comap ((M.Z.closedCube M.E).map (Cube.stop j)).hom
  ncf := M.ncf.closedCube M.projective

lemma closed : Cube.IsClosedCube M.line.F M.E :=
  M.Z.isClosedCube _

abbrev ordinary := M.line.ordinary.obj Cube.empty

def ordinaryCart : Cart R.L.ord M.ordinary M.Z :=
  M.line.ordinaryCart.app Cube.empty

def factorOrd : Cart (𝟙 _) M.ordinary R.Y :=
  M.ordinaryCart.factor M.j _ (Category.id_comp _)

def slice : G.Slice (ordBase R.L) M.ordinary := R.slice.baseChange M.factorOrd (Category.id_comp _)

lemma slice_g : M.slice.g = R.slice.g := by
  apply ContinuousMap.ext
  intro x
  exact congrArg R.slice.g (Subtype.ext (Scheme.pt.pt_id x.val))

lemma slice_D (i) : M.slice.D i = (M.E i).comap M.ordinaryCart.hom := by
  rw [slice,Orchard.Slice.baseChange_D, ← M.comap,
    ← Scheme.IdealSheafData.comap_comp,factorOrd,Cart.factor_hom]

lemma cube : M.slice.IsCube M.line.ordinary := by
  have h := M.closed.baseChange M.line.ordinaryCart
  exact ⟨h.cartesian,h.closed,fun i ↦ by rw [M.slice_D]; exact h.range_axis i⟩

lemma dense_ord (j : Cube (Fin F.n)) :
    Dense {y | (M.line.F.obj j).π y ∉ R.L.D.support} :=
  (M.line.ncf.ncf j).dense_ordinary

lemma dense_j : DenseRange M.j.hom :=
  (M.dense_ord Cube.empty).mono fun y hy ↦
    (NcfBase.range_of_pullback M.j.pb R.ord y).mpr hy

abbrev axis (i : Fin F.n) : (M.line.F.obj (.one i)) ⟶ M.Z :=
  M.line.F.map (Cube.stop (.one i))

lemma boundary (i : Fin F.n) (y) :
    M.g ((M.axis i).hom y) ∈ (F.D i).support := by
  refine closure_minimal ?_ ((F.D i).support.isClosed.preimage
    (M.g.continuous.comp (M.axis i).hom.continuous)) (M.dense_ord (.one i) y)
  intro t ht
  change M.g ((M.axis i).hom t) ∈ (F.D i).support
  obtain ⟨x,hx⟩ := (NcfBase.range_of_pullback M.j.pb R.ord ((M.axis i).hom t)).mpr
    (by rw [← comp_apply,(M.axis i).over]; exact ht)
  have h : x ∈ (R.slice.D i).support := by
    rw [← M.comap, Scheme.IdealSheafData.support_comap]
    change M.j.hom x ∈ ((M.E i).support : Set _)
    exact (M.closed.range_axis i).le ⟨t,hx.symm⟩
  rw [Orchard.Slice.D, Scheme.IdealSheafData.support_comap] at h
  rw [← hx, ← Scheme.Hom.comp_apply,M.comm]
  exact h

abbrev affine : SchFT k₀[X] := M.line.affine.obj Cube.empty

def affineCart : Cart R.L.aff.inc M.affine M.Z :=
  M.line.affineCart.app Cube.empty

def factorAff : Cart R.L.ordAff R.Y M.affine :=
  M.j.factor M.affineCart _ R.L.ordAff_inc

lemma factorAff_hom : M.factorAff.hom ≫ M.affineCart.hom = M.j.hom :=
  M.j.factor_hom ..

lemma factorAff_dense : DenseRange M.factorAff.hom := by
  have : IsOpenImmersion M.affineCart.hom :=
    MorphismProperty.of_isPullback M.affineCart.pb.flip inferInstance
  have : IsDominant (M.factorAff.hom ≫ M.affineCart.hom) :=
    M.factorAff_hom.symm ▸ (⟨M.dense_j⟩ : IsDominant M.j.hom)
  have := IsDominant.of_comp_of_isOpenImmersion M.factorAff.hom M.affineCart.hom
  exact M.factorAff.hom.denseRange

def p : M.affine.X ⟶ F.X.X := M.affineCart.hom ≫ M.g

lemma p_comm : M.factorAff.hom ≫ M.p = R.slice.p := by
  rw [p, ← Category.assoc,M.factorAff_hom,M.comm]

lemma p_over (o : Over R M) :
    M.p ≫ F.X.π = M.affine.π ≫ Sp.map C := by
  unfold Over at o
  rw [p,Category.assoc,o,M.affineCart.pb.w_assoc,R.L.aff.over]

lemma image (o : Over R M) (y : M.affine.X) : ¬IsUnit (R.H (CuspBase.map F.X M.p (M.p_over o) y)) :=
  R.image (M.p_over o) _ M.p_comm M.factorAff_dense y

lemma boundary_affine (i : Fin F.n) (y) :
    M.p ((M.line.affine.map (Cube.stop (.one i))).hom y) ∈ (F.D i).support := by
  have e : (M.line.affine.map (Cube.stop (.one i))).hom ≫ M.affineCart.hom =
      (M.line.affineCart.app _).hom ≫ (M.axis i).hom :=
    M.line.affineCart.naturality _
  rw [← Scheme.Hom.comp_apply,p, ← Category.assoc,e]
  exact M.boundary i _

def beacon (o : Over R M) : M.line.Beacon F.r where
  face i := {y | (M.p ≫ R.x) y ∉ PSpace.chart i}
  closed i := (PSpace.chart i).isOpen.isClosed_compl.preimage (M.p ≫ R.x).continuous
  cover y hy := R.cover (M.p_over o) y hy (M.image o y)
  separated y _ := by
    obtain ⟨i,hi⟩ := PSpace.exists_mem_chart ((M.p ≫ R.x) y)
    exact ⟨i,not_not.mpr hi⟩
  boundary i y _ h := (F.memW _).mp (R.first _ h) i (M.boundary_affine i y)

def curve (o : Over R M) : G.Curve where
  m := M.n
  C := M.line
  beacon := M.beacon o
  witness := {
    p := M.p
    over := M.p_over o
    x := R.x
    finite := R.finite
    surj := R.surj
    faces := fun _ ↦ rfl
    H := R.H
    reg := R.reg
    center := R.center
    image := M.image o
    bij := R.bij (M.p_over o) _ M.p_comm M.factorAff_dense }
  slice := M.slice
  cube := M.cube

end Model

end Cultivation.Recipe

theorem Orchards.of_hypotheses
    [Analytic.Connectivity] [Betti.AnalyticMoves]
    (bub : BubbleTheorem) [LineGeometry.Existence] [Resolution] :
    Orchards := by
  intro k _ _ ζ F
  obtain ⟨G,h⟩ := Cultivation.farm_arc bub F
  refine ⟨G, fun γ ↦ ?_⟩
  obtain ⟨R,hR⟩ := h γ
  obtain ⟨M,o⟩ := R.exists_model
  refine ⟨M.curve o, ?_, show Captures M.slice.g γ by rwa [M.slice_g]⟩
  obtain ⟨z,nz,hz⟩ := R.big
  change 2 ≤ R.L.d.natDegree
  by_contra hn
  have e : R.L.d = X := by
    ext i
    match i with
    | 0 => simpa using R.L.aff.coeff_zero
    | 1 => simpa using R.L.aff.coeff_one
    | i+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_X]; simp
  rw [e,eval₂_X] at hz
  exact nz hz

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

end
end
end
