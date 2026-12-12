module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamBig
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCompactify
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSlice
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Cusp

namespace Cultivation.Recipe

open Scheme.Hom

variable {F : Farm} {G : TameFamily F} (R : Recipe G)

/-! ## Comparison with a proper model on the affine line

Suppose Y' maps to X, extending the map on the ordinary locus
(where it matches the naive family).
-/

section affine

open Scheme.pt

variable {Y' : SchFT ℚ[X]} {p : Y'.X ⟶ F.X.X}

lemma map_zero (y : Y'.X) (hy : y ∈ zeroFiber Y') :
    Cusp.map F.X p y = Cusp.zero F.X (p y) := by
  let z := Y'.X.ptRes y
  have ez : z.support = y := by simp [z]
  have hv : (Y'.π.pt z).toRingHom X = 0 := by
    rw [← Sp.eval_raw, ← not_not (a := _ = 0), ← Ne.eq_def, eval_ne_zero_iff,
      Sp.raw_unit_iff,support_pt,ez]
    exact not_not.mpr hy
  suffices h : (Cusp.map F.X p).pt z = (Cusp.zero F.X).pt (p.pt z) by
    simpa only [support_pt,ez] using congrArg Scheme.pt.support h
  apply (Sp.isPullback_rat F.X.π (Sp.map C)).pt_ext
  · simp only [← pt_comp,Cusp.map,Cusp.zero,Category.assoc,prod.lift_fst,Category.comp_id]
  · rw [← pt_comp, Cusp.map, prod.lift_snd, ← pt_comp (Cusp.zero F.X),
      Cusp.zero, prod.lift_snd, pt_comp, Sp.map_pt, ← Sp.pt_toRingHom (Y'.π.pt z)]
    congr 1
    ext <;> simp [hv]

lemma cover (y : Y'.X) (hy : y ∈ zeroFiber Y')
    (hz : ¬IsUnit (R.H (Cusp.map F.X p y))) :
    ∃ i, (p ≫ R.x) y ∉ PSpace.chart i := by
  by_contra! hall
  apply hz
  rw [map_zero y hy, ← isUnit_rawMap, R.center,isUnit_rawMap, Finset.prod_apply]
  exact Finset.prod_induction _ _ (fun _ _ ↦ IsUnit.mul) isUnit_one (fun i _ ↦ (PSpace.isUnit_X ..).mpr (hall i))

abbrev inc : (F.X.X ⨯ Sp R.L.line.R) ⟶ Space F.X :=
  prod.map (𝟙 _) R.L.ordAff

abbrev embed : R.Y.X ⟶ (F.X.X ⨯ Sp R.L.line.R) :=
  prod.lift R.slice.p R.Y.π

variable (a : SFT.Cart R.L.ordAff R.Y Y') (comm : a.hom ≫ p = R.slice.p)

include comm

lemma eq_map : a.hom ≫ Cusp.map F.X p = R.embed ≫ R.inc := by
  simp [Cusp.map,inc,embed,comm,a.pb.w]

lemma image (dense : DenseRange a.hom) (y : Y'.X) :
    ¬ IsUnit (R.H (Cusp.map F.X p y)) := by
  obtain ⟨_,i,h⟩ := R.reg.exists_isHypersurface
  rw [← h.mem_support_iff]
  refine closure_minimal ?_ (i.ker.support.isClosed.preimage (Cusp.map F.X p).continuous) (dense y)
  rintro _ ⟨z,rfl⟩
  rw [Set.mem_preimage,← comp_apply,R.eq_map a comm,SetLike.mem_coe,h.mem_support_iff,
    comp_apply,← isUnit_rawMap]
  exact R.eqn.nonunit _

lemma bij (dense : DenseRange a.hom) (t : (Sp ℚ[X]).pt ℂ) (ht : t.toRingHom R.L.d ≠ 0) :
    Set.BijOn (Cusp.map F.X p).pt {y | Y'.π.pt y = t}
      {z | (prod.snd : Space F.X ⟶ _).pt z = t ∧ ¬IsUnit (R.H z.support)} := by
  obtain ⟨s,rfl⟩ := lift_ordAff_pt t ht
  have pb : IsPullback R.inc prod.snd prod.snd R.L.ordAff :=
    (IsPullback.of_prod_snd_with_id ..).flip
  have res := a.pb.bijOn_pt s
  refine ⟨fun y hy ↦ ⟨?_,?_⟩, ?_, ?_⟩
  · rwa [← pt_comp,Cusp.map,prod.lift_snd]
  · rw [support_pt]
    exact R.image a comm dense _
  · intro y hy z hz he
    obtain ⟨y,_,rfl⟩ := res.2.2 hy
    obtain ⟨z,_,rfl⟩ := res.2.2 hz
    rw [← pt_comp, ← pt_comp,R.eq_map a comm] at he
    have : IsClosedImmersion R.embed := R.eqn.closed
    have : IsOpenImmersion R.inc := MorphismProperty.of_isPullback pb.flip inferInstance
    exact congrArg _ ((R.embed ≫ R.inc).pt_injective he)
  · rintro z ⟨hz,v⟩
    obtain ⟨z,hz',rfl⟩ := (pb.bijOn_pt s).2.2 hz
    obtain ⟨y,rfl⟩ : z ∈ Set.range R.embed.pt := by
      apply (R.eqn.mem_range_pt_iff _).mpr
      rw [← eval_pt, ← not_ne_iff, eval_ne_zero_iff]
      exact v
    refine ⟨a.hom.pt y, res.1 ?_, ?_⟩
    · simpa only [Set.mem_ofPred, ← pt_comp, embed,prod.lift_snd] using hz'
    · rw [← pt_comp, ← pt_comp,R.eq_map a comm]

end affine

/-! ## Compactification -/

abbrev Model :=
  NcfBase.Extension R.L.s R.L.D R.L.ord R.Y R.slice.p R.slice.D

lemma exists_model [Resolution] : Nonempty R.Model :=
  R.L.base.compactify R.ord F.X.π R.slice.p R.eqn.closed R.slice.snc

namespace Model

open SFT

variable {R} (M : R.Model)

abbrev line : NcfLine (Cube (Fin F.n)) (Fin M.n) ℚ where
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

def slice : G.Slice M.ordinary := R.slice.baseChange M.factorOrd

lemma slice_g : M.slice.g = R.slice.g := by
  apply ContinuousMap.ext
  intro x
  exact congrArg R.slice.g (Scheme.pt.pt_id x)

lemma slice_D (i) : M.slice.D i = (M.E i).comap M.ordinaryCart.hom := by
  rw [slice,TameFamily.Slice.baseChange_D, ← M.comap,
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
  rw [TameFamily.Slice.D, Scheme.IdealSheafData.support_comap] at h
  rw [← hx, ← Scheme.Hom.comp_apply,M.comm]
  exact h

abbrev affine : SchFT ℚ[X] := M.line.affine.obj Cube.empty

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

lemma image (y : M.affine.X) : ¬IsUnit (R.H (Cusp.map F.X M.p y)) :=
  R.image _ M.p_comm M.factorAff_dense y

lemma boundary_affine (i : Fin F.n) (y) :
    M.p ((M.line.affine.map (Cube.stop (.one i))).hom y) ∈ (F.D i).support := by
  have e : (M.line.affine.map (Cube.stop (.one i))).hom ≫ M.affineCart.hom =
      (M.line.affineCart.app _).hom ≫ (M.axis i).hom :=
    M.line.affineCart.naturality _
  rw [← Scheme.Hom.comp_apply,p, ← Category.assoc,e]
  exact M.boundary i _

def beacon : M.line.Beacon F.r where
  face i := {y | (M.p ≫ R.x) y ∉ PSpace.chart i}
  closed i := (PSpace.chart i).isOpen.isClosed_compl.preimage (M.p ≫ R.x).continuous
  cover y hy := R.cover y hy (M.image y)
  separated y _ := by
    obtain ⟨i,hi⟩ := PSpace.exists_mem_chart ((M.p ≫ R.x) y)
    exact ⟨i,not_not.mpr hi⟩
  boundary i y _ h := (F.memW _).mp (R.first _ h) i (M.boundary_affine i y)

def curve : G.Curve where
  m := M.n
  C := M.line
  beacon := M.beacon
  witness := {
    p := M.p
    x := R.x
    finite := R.finite
    surj := R.surj
    faces := fun _ ↦ rfl
    H := R.H
    reg := R.reg
    center := R.center
    image := M.image
    bij := R.bij _ M.p_comm M.factorAff_dense }
  slice := M.slice
  cube := M.cube

end Model

end Cultivation.Recipe

open TameFamily.Curve

public theorem TameGeometryBig.assemblyStep
    [Analytic.Connectivity] [Betti.AnalyticMoves]
    (bub : BubbleTheorem) [LineGeometry.Existence] [Resolution]
    [FortificationBig] :
    TameGeometryBig := by
  constructor
  intro F
  obtain ⟨G,h⟩ := Cultivation.farm_arc bub F
  refine ⟨G, fun p _ _ γ ↦ ?_⟩
  obtain ⟨R,hR⟩ := h γ
  obtain ⟨M⟩ := R.exists_model
  exact FortificationBig.fortify M.curve R.big p γ (show Captures M.slice.g γ by rwa [M.slice_g])

end OAI.NumberTheory.Transcendence.MumfordTate.M
