module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EtaleDiskConnection
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
import all OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.HorizontalLifts

/-!
# Flat sections along étale coordinate disks

A solution of the coordinate Katz equation lifts to a Betti class on the
disk. Specialization identifies its periods at every point of the disk.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open Katz LogFam PeriodRelations.Adelic.Relative.GenericFiber

namespace EtaleDiskFamily

variable (D : EtaleDiskFamily) (W : Cell D.J) (i : ℤ)

def bettiToDeRham : W.HSh D.Z ℂ i →+ D.H W i :=
  (D.c.single.arrow.hcell W i).comp ((Sites.Map.id _).contra W i
    (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom)

@[implicit_reducible]
def algebraicScalars : Cx.ScalarF D.R (DR D.F) := drScalar D.F D.α

end EtaleDiskFamily

open Analytic Geo

namespace EtaleDiskFamily

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  DR DMap.hcell hcoeff EtaleDiskFamily.comparison Fiber.compare

attribute [local instance] algebraicScalars

open CategoryTheory.Functor (whiskerLeft)

variable (D : EtaleDiskFamily)

abbrev sft := toSFT D.F D.h

def fiberInclusion (z : D.U) {v : D.S.X.pt ℂ} (h : D.e z = v) :
    D.sft ⋙ SFT.anFunctor v ⟶ D.Z :=
  whiskerLeft D.sft <|
    whiskerLeft (SFT.anOver _) (Betti.SpaceOver.ev D.e z h)

abbrev BettiOverDisk (W : Cell D.J) (i : ℤ) := (W.map D.sft).probeB D.e ℂ i

lemma mapS_evalBetti {W : Cell D.J} {i : ℤ} (z : D.U) {v : D.S.X.pt ℂ}
    (h : D.e z = v) (x : D.BettiOverDisk W i) :
    W.mapS D.sft _ ℂ i ((W.map D.sft).evB ℂ i D.e z h x) =
      W.natS ℂ i (D.fiberInclusion z h) (W.mapS D.sft _ ℂ i x) :=
  W.mapS_natS D.sft ℂ i _ x

abbrev complexPoint := Sp.pt (RingHom.id ℂ)

structure Specialization where
  z : D.U
  base : LogSch.units (Sp ℂ) ⟶ D.S
  Y : D.J ⥤ SchFT ℂ
  diagramMap : DMap (Y ⋙ ofSFT _) D.F base
  cartesian : SFT.CartNat base.hom Y D.sft
  hom_eq : ∀ j, (cartesian.app j).hom = (diagramMap.app j).hom.hom
  point_eq : base.hom.pt complexPoint = D.e z

namespace Specialization

variable {D} (s : D.Specialization)

def fiberToDisk : Fiber.an (.id _) s.Y ⟶ D.Z :=
  s.cartesian.an s.point_eq ≫ D.fiberInclusion s.z rfl

lemma fiberToDisk_apply (j : D.J) (x : (Fiber.an (.id _) s.Y).obj j) :
    D.fiberPoint (s.fiberToDisk.app j x) = (s.diagramMap.app j).hom.hom.pt x.val := by
  rw [← s.hom_eq]; rfl

lemma compatible :
    D.anchors.Compatible s.fiberToDisk ((cmp (.id _) s.Y).comp s.diagramMap.plsMap.arrow) :=
  Anchors.compatible_cmp _ _ D.anchors s.diagramMap
    (by
      change (s.base.hom ≫ D.p.hom).pt complexPoint = D.pt
      rw [Scheme.pt.pt_comp, s.point_eq, D.probe_over_base])
    s.fiberToDisk s.fiberToDisk_apply

abbrev model := fiber (.id _) s.Y

abbrev lift := s.compatible.lift

lemma restrictAlgebraicForms :
    (diffs D.F).Allows s.model.absDiff (s.lift.comp D.unit.toMap) :=
  ((cmp_allows _ _).comp s.diagramMap.allows).congr s.compatible.lift_unit.symm

lemma restrictRelativeForms : D.relD.Allows s.model.absDiff s.lift := by
  have h : D.absD.Allows s.model.absDiff s.lift :=
    PLCoeffs.abs_allows s.compatible.lift_isHol
  intro j
  refine DiffSh.allows_join (h j) (DiffSh.allows_rel ?_ ?_)
  · exact fun b => (s.restrictAlgebraicForms j).const (DiffSh.rel_const _ b)
  · exact fun b => (s.restrictAlgebraicForms j).logConst (DiffSh.rel_logConst _ b)

def arrow : D.rel.Arrow (Fiber.fc (.id _) s.Y) :=
  s.restrictRelativeForms.map.arrow

lemma square :
    s.arrow.comp D.arrow =
      (Fiber.arrow (.id _) s.Y).comp s.diagramMap.formsMap.arrow :=
  (s.restrictRelativeForms.comp_congr D.allows s.restrictAlgebraicForms rfl).trans
    ((cmp_allows _ _).comp_congr s.diagramMap.allows s.restrictAlgebraicForms s.compatible.lift_unit.symm).symm

open HolRing

lemma scalar (j : D.J) (b : HolFunc D.U) :
    (s.lift.app j).ring.sections (D.scalar j b) =
      (s.model.pl.obj j).A.holScalar (b s.z) := by
  refine HolSheaf.sections_ext (X := (s.Y.obj j).π.An complexPoint) (fun x => ?_)
  let y : (Fiber.an (.id _) s.Y).obj j := x
  exact ((s.compatible.lift_isHol j y).value_apply _).trans
    ((D.value_scalar j b (s.fiberToDisk.app j x)).trans (value.commutes (b s.z)).symm)

lemma maps : D.c.Maps (Fiber.c (.id _) s.Y) (HolFunc.eval s.z).toRingHom s.arrow :=
  s.restrictRelativeForms.maps _ _ _ s.scalar

variable (W : Cell D.J) (i : ℤ)

def evaluate : D.H W i →ₛₗ[(HolFunc.eval s.z).toRingHom] Fiber.H (.id _) s.Y W i :=
  letI := D.c.scalar
  letI := (Fiber.c (.id _) s.Y).scalar
  { s.arrow.cx.hcell W i with map_smul' := s.maps.semilinear.hcell_smul W i }

lemma evaluate_comparison (x : hcell D.F W i) :
    s.evaluate W i (D.comparison W i x) = Fiber.compare (.id _) s.Y W i (s.diagramMap.hcell W i x) := by
  let _ := (constMap D.F D.α).scalar
  let _ := (Fiber.ac s.Y).scalar
  rw [D.comparison_apply, Fiber.compare_apply, hcoeff_hcell D.α]
  have e := congrArg (fun q => q.cx.hcell W i) s.square
  simp only [CDGACoeffs.Arrow.comp_cx, Coeffs.Arrow.hcell_comp] at e
  exact DFunLike.congr_fun e (hcoeff D.F D.α W i x)

lemma evaluate_betti (x : W.HSh D.Z ℂ i) :
    s.evaluate W i (D.bettiToDeRham W i x) = Fiber.betti (.id _) s.Y W i
      ((topSites.preMap s.fiberToDisk).restrict W ℂ i x) := by
  have he : (HolFunc.eval s.z).toRingHom.toAddMonoidHom.comp
      (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom = AddMonoidHom.id ℂ :=
    AddMonoidHom.ext (HolFunc.eval s.z).commutes
  refine (s.maps.single_hcell W i ((Sites.Map.id _).contra W i
    (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom x)).trans ?_
  rw [← Sites.Map.contra_comp_apply, Sites.Map.id_comp, he, ← Sites.Map.restrict_eq]
  rfl

end Specialization

end EtaleDiskFamily

/-! ## Horizontal lift -/

namespace EtaleDiskFamily

open Analytic HolRing Prelog Function

variable (D : EtaleDiskFamily)

def HasTrivialLogStructure : Prop := ∀ j x, (D.F.obj j).total.TrivialAt x

lemma constantToDeRham_qiso (tr : D.HasTrivialLogStructure) : D.anchors.hol.abs_over.constMap.single.Qiso := by
  intro j z
  let x := D.inclusion j z
  have : Smooth (D.π j) := D.smooth j
  let c := D.anchors.hol.abs_over.constMap
  let d := (DiffSh.hol_over (holLog ((D.π j).An D.pt))).constMap
  refine @PeriodRelations.Adelic.GaussManin.OpenDisk.hol_const_qiso ((D.π j).AOs x) (HolOs x)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    ((D.P.obj j).log.stalk z) (fun m => ?_)
    ((D.π j).anHolOs x) ((D.π j).bijective_anHolOs x)
    ((c.app j).app z) (d.app x)
    (fun _ => rfl) (fun _ => rfl)
    (Form.holConst_qiso _ x)
  exact (tr j ((D.anchors.obj j).support z) m).map ((D.anchors.obj j).toO.stalk z)

variable (W : Cell D.J) (i : ℤ)

lemma exists_betti_of_horizontal (tr : D.HasTrivialLogStructure) (x : D.H W i) (hx : D.connection W i x = 0) :
    ∃ y, D.bettiToDeRham W i y = x := by
  obtain ⟨z, rfl⟩ := D.jet.abs_lift D.regular W i x hx
  obtain ⟨y, rfl⟩ := ((D.constantToDeRham_qiso tr).bijective_hcell W i).surjective z
  have h : D.anchors.hol.abs_over.constMap.Maps D.c (algebraMap ℂ (HolFunc D.U))
      D.jet.π.arrow :=
    D.allows_relative.maps _ _ _ (fun j c => (D.scalar_complex j c).symm)
  use y
  have e := h.single_hcell W i y
  rw [CDGACoeffs.Map.arrow_cx, ← CDGACoeffs.Map.cxHom_arrow,
    Coeffs.Hom.hcell_arrow, Coeffs.Hom.hcell_arrow] at e
  exact e.symm

open LogFam Katz Betti Geo

lemma isSFT_projection (j : D.J) : IsSFT (D.π j) := by
  have := isAffineHom_of_isAffine (Sp.map D.g)
  have : IsAffineHom D.p.hom := inferInstanceAs (IsAffineHom (Sp.map D.g))
  have := D.h j
  have := D.smooth j
  exact ⟨⟩

lemma bettiRegular [AnRegular] (j : D.J) : BettiRegular (D.Z.obj j) := by
  have := D.isSFT_projection j
  let X : SchFT D.k := ⟨_, D.π j⟩
  exact (X.bettiRegular D.pt).of_isOpenEmbedding (D.isOpenEmbedding_inclusion j)

attribute [local irreducible] DR katz comparison H bettiToDeRham
attribute [local instance] algebraicScalars

variable {ι : Type} [Fintype ι]

lemma connection_sum_eq_zero (b : ι → hcell D.F W i) (f : ι → HolFunc D.U)
    (C : ι → ι → D.R)
    (hb : ∀ j, katz D.F D.p D.w W i (b j) = ∑ l, C l j • b l)
    (hf : ∀ l, HolFunc.derivative (f l) + ∑ j, D.σ (C l j) * f j = 0) :
    D.connection W i (∑ l, f l • D.comparison W i (b l)) = 0 := by
  simp_rw [map_sum, D.connection_smul, D.connection_comparison, hb, map_sum, LinearMap.map_smulₛₗ,
    Finset.smul_sum, ← mul_smul, mul_comm (f _)]
  rw [Finset.sum_add_distrib, Finset.sum_comm, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [← Finset.sum_smul, ← add_smul, hf, zero_smul]

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  DMap.hcell Specialization.evaluate Katz.Fiber.H Katz.Fiber.betti

theorem exists_periodRelation [AnRegular] (tr : D.HasTrivialLogStructure)
    (b : ι → hcell D.F W i) (f : ι → HolFunc D.U)
    (C : ι → ι → D.R)
    (hb : ∀ j, katz D.F D.p D.w W i (b j) = ∑ l, C l j • b l)
    (hf : ∀ l, HolFunc.derivative (f l) + ∑ j, D.σ (C l j) * f j = 0) :
    ∃ x : D.BettiOverDisk W i, ∀ s : D.Specialization,
      (W.map s.Y).PeriodNRel (.id _) i
        (∑ l, f l s.z • (W.mapN s.Y i).symm (s.diagramMap.hcell W i (b l)))
        ((W.cartAlong s.cartesian).pullB ℂ i s.point_eq ((W.map D.sft).evB ℂ i D.e s.z rfl x)) := by
  obtain ⟨x', hx⟩ := D.exists_betti_of_horizontal W i tr _ (D.connection_sum_eq_zero W i b f C hb hf)
  refine ⟨(W.mapS D.sft _ ℂ i).symm (W.shBet D.Z ℂ i x'), fun s => ?_⟩
  apply Katz.Fiber.period _ _ _ _ _ _ ((topSites.preMap s.fiberToDisk).restrict W ℂ i x')
  · rw [Cell.Along.mapS_pullB_cartAlong, D.mapS_evalBetti, ← LinearMap.comp_apply, ← Cell.natS_comp,
      LinearEquiv.apply_symm_apply]
    exact ((W.zigs D.Z ℂ i D.bettiRegular).zig_shBet x').nat s.fiberToDisk
  · rw [← s.evaluate_betti, hx]
    simp only [map_sum, map_smul (W.mapN s.Y i),
      LinearEquiv.apply_symm_apply, LinearMap.map_smulₛₗ, Specialization.evaluate_comparison]
    rfl

end EtaleDiskFamily

/-! ## Betti sections along a coordinate -/

namespace EtaleCoordinateDisk

variable {A : Type} [CommRing A] {a : Axis A} {U : Opens ℂ}
variable {J : Type} [SmallCategory J] (F : J ⥤ SchFT A) (sm : ∀ j, Smooth (F.obj j).π)
    (b : EtaleCoordinateDisk a U)

lemma exists_holomorphicSolution {n : Type} [Fintype n] (C : n → n → A)
    (f : n → ℂ → ℂ)
    (h : ∀ l, ∀ z : U, HasDerivAt (f l) (-(∑ j, b.eval z (C l j) * f j z)) z) :
    ∃ g : n → HolFunc U,
      (∀ l, ∀ z : U, g l z = f l z) ∧
      ∀ l, HolFunc.derivative (g l) + ∑ j, b.hol (C l j) * g j = 0 := by
  have a (l) : AnalyticOnNhd ℂ (f l) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (h l ⟨z, hz⟩).differentiableAt.differentiableWithinAt) U.isOpen
  let g (l) := HolFunc.mk (f l) (a l)
  refine ⟨g, fun _ _ => rfl, fun l => ?_⟩
  rw [add_eq_zero_iff_eq_neg]
  refine HolFunc.ext fun z => ((g l).hasDerivAt z).unique ?_
  simp only [HolFunc.neg_apply, HolFunc.sum_apply, HolFunc.mul_apply, b.hol_apply]
  exact (h l z).congr_of_eventuallyEq (HolFunc.event_mk ..)

def diskFamily (sm : ∀ j, Smooth (F.obj j).π) : EtaleDiskFamily where
  R := A
  a := a
  U := U
  b := b
  J := J
  F := F ⋙ ofSFT _
  h j := inferInstanceAs (IsSFT (F.obj j).π)
  tr := a.transv sm
  smooth j := by
    have : Smooth (Sp.map a.const) :=
      Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x => (a.chart x).smoothAt
    have := sm j
    change Smooth ((F.obj j).π ≫ Sp.map a.const)
    infer_instance

lemma trivialLogStructure : (diskFamily F b sm).HasTrivialLogStructure :=
  fun _ => LogSch.trivialAt_units _

def specialization {Y : J ⥤ SchFT ℂ} (z : U) (c : SFT.CartNat (Sp.map (b.eval z)) Y F) :
    (diskFamily F b sm).Specialization where
  z := z
  base := LogSch.unitsMap _
  Y := Y
  diagramMap := c.units
  cartesian := c
  hom_eq _ := rfl
  point_eq := Geo.hol_pt_comp (RingHom.id_comp _)

attribute [local irreducible] DR katz Cell.mapN

variable (W : Cell J) (i : ℤ) {n : Type} [Fintype n]

lemma mapN_pull_eq {Y : J ⥤ SchFT ℂ} (z : U) (c : SFT.CartNat (Sp.map (b.eval z)) Y F)
    (x : (W.map F).HN i) :
    (W.mapN Y i).symm (c.units.hcell W i (W.mapN F i x)) =
      (W.cartAlong c).pullN i x :=
  (W.mapN Y i).symm_apply_eq.mpr (W.mapN_pull c x).symm

attribute [local irreducible] DMap.hcell

lemma eq_sum_periods_of_specialization [Geo.Comparison] (z : U) {Y : J ⥤ SchFT ℂ}
    (c : SFT.CartNat (Sp.map (b.eval z)) Y F)
    (e : n → (W.map F).HN i) (f : n → ℂ)
    (y : (W.map F).HB (Sp.pt (b.eval z)) ℂ i)
    (h : (W.map Y).PeriodNRel (.id _) i
      (∑ l, f l • (W.mapN Y i).symm (c.units.hcell W i (W.mapN F i (e l))))
      ((W.cartAlong c).pullB ℂ i (Geo.hol_pt_comp (RingHom.id_comp _)) y)) :
    y = ∑ l, f l • (W.map F).periodN (b.eval z) i (e l) := by
  apply ((W.isCart_cartAlong c).bijective_pullB ℂ i
    (Geo.hol_pt_comp (RingHom.id_comp _))).injective
  rw [← (Cell.period_eq_iff ..).mpr h.periodRel]
  simp only [mapN_pull_eq, map_sum, map_smul, Cell.Along.pullB_periodN_complex]

variable [Geo.Comparison] [Betti.AnRegular]

include sm in
/-- A solution of the Katz system along an étale coordinate lifts to a Betti class on the disk. -/
public theorem exists_flatSection (e : n → (W.map F).HN i) (C : n → n → A)
    (he : ∀ j, a.op W F i (e j) = ∑ l, C l j • e l)
    (f : n → ℂ → ℂ)
    (hf : ∀ l, ∀ z : U, HasDerivAt (f l) (-(∑ j, b.eval z (C l j) * f j z)) z) :
    ∃ x : (W.map F).probeB b.probe ℂ i, ∀ z : U,
      (W.map F).evB ℂ i b.probe z rfl x =
        ∑ l, f l z • (W.map F).periodN (b.eval z) i (e l) := by
  have he' (j) : katz (F ⋙ ofSFT _) a.proj a.dt W i (W.mapN F i (e j)) =
      ∑ l, C l j • W.mapN F i (e l) := by
    rw [← Axis.op_eq, he]
    simp only [map_sum, map_smul]
  obtain ⟨g, hg, ode⟩ := b.exists_holomorphicSolution C f hf
  obtain ⟨x, hx⟩ := (diskFamily F b sm).exists_periodRelation W i (trivialLogStructure F sm b)
    (fun j => W.mapN F i (e j)) g C he' ode
  refine ⟨x, fun z => ?_⟩
  simp_rw [← hg]
  let c := SFT.cartNat F (Sp.map (b.eval z))
  exact eq_sum_periods_of_specialization F b W i z c e (fun l => g l z) _ (hx (specialization F sm b z c))

end EtaleCoordinateDisk

end OAI.NumberTheory.Transcendence.IteratedPeriods
