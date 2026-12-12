module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EtaleCoordinateDisk
public import OAI.NumberTheory.Transcendence.Geo.Katz.Fiber
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import all OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.OpenDisk

/-!
# Gauss–Manin connection on an étale coordinate disk

The analytic de Rham complex over the disk carries a connection.
Pullback from the algebraic family intertwines this connection with the
directional Gauss–Manin operator.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open Katz LogFam PeriodRelations.Adelic.Relative.GenericFiber

structure EtaleDiskFamily where
  R : Type
  [ring : CommRing R]
  a : Axis R
  U : Opens ℂ
  b : EtaleCoordinateDisk a U
  J : Type
  [cat : SmallCategory J]
  F : J ⥤ LogFam (.units (Sp R))
  h : ∀ j, IsSFT (F.obj j).π.hom
  tr : Transverse F a.proj a.dt
  smooth : ∀ j, Smooth ((F.obj j).π.hom ≫ a.proj.hom)

namespace EtaleDiskFamily

attribute [instance] ring cat

open Analytic HolRing

variable (D : EtaleDiskFamily)

abbrev k := D.a.B
abbrev S := LogSch.units (Sp D.R)
abbrev p := D.a.proj
abbrev w := D.a.dt
abbrev g := D.a.const
abbrev t := D.a.t
abbrev σ := D.b.hol
abbrev κ := D.b.κ
abbrev e := D.b.probe

abbrev Z := toSFT D.F D.h ⋙ SFT.anProbe D.e

abbrev pt := Sp.pt D.κ

abbrev total := D.F ⋙ post D.p

abbrev π (j : D.J) : (D.F.obj j).X ⟶ Sp D.k := (D.F.obj j).π.hom ≫ D.p.hom

abbrev f (j : D.J) := (D.F.obj j).π.hom

lemma probe_over_base (z : D.U) : D.p.hom.pt (D.e z) = D.pt :=
  D.b.probe_base z

def fiberPoint {j : D.J} (z : D.Z.obj j) : (D.F.obj j).X.pt ℂ := z.val.1

def diskPoint {j : D.J} (z : D.Z.obj j) : D.U := z.val.2

lemma fiberPoint_over_diskPoint {j : D.J} (z : D.Z.obj j) : (D.F.obj j).π.hom.pt (D.fiberPoint z) = D.e (D.diskPoint z) :=
  z.property

lemma fiberPoint_over_base {j : D.J} (z : D.Z.obj j) : (D.π j).pt (D.fiberPoint z) = D.pt := by
  rw [π, Scheme.pt.pt_comp, D.fiberPoint_over_diskPoint, D.probe_over_base]

lemma continuous_fiberPoint (j : D.J) : Continuous (D.fiberPoint (j := j)) := by
  change Continuous (fun z : {p : (D.F.obj j).X.pt ℂ × D.U //
    (D.F.obj j).π.hom.pt p.1 = D.e p.2} => z.val.1)
  exact continuous_subtype_val.fst

def inclusion (j : D.J) : C(D.Z.obj j, (D.π j).An D.pt) :=
  ⟨fun z => ⟨D.fiberPoint z, D.fiberPoint_over_base z⟩, (D.continuous_fiberPoint j).subtype_mk _⟩

@[implicit_reducible]
def anchors : Anchors D.total D.pt D.Z where
  obj j := ⟨D.inclusion j⟩
  move _ _ := rfl

lemma isOpen_range_inclusion (j : D.J) : IsOpen (Set.range (D.inclusion j)) := by
  convert D.b.isOpen_preimage_range_probe (fun z : (D.π j).An D.pt => (D.f j).pt z.val)
    ((D.f j).continuous_pt.comp continuous_subtype_val)
    (fun z => by rw [← Scheme.pt.pt_comp]; exact z.property) using 1
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (D.fiberPoint_over_diskPoint z).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨(x.val, y), hy.symm⟩, rfl⟩

lemma isOpenEmbedding_inclusion (j : D.J) : IsOpenEmbedding (D.inclusion j) := by
  refine ⟨?_, D.isOpen_range_inclusion j⟩
  apply IsEmbedding.of_comp (D.inclusion j).continuous
    (g := fun z => (z.val, (D.f j).pt z.val))
    (continuous_subtype_val.prodMk ((D.f j).continuous_pt.comp continuous_subtype_val))
  have h : IsEmbedding (fun z : D.Z.obj j => (D.fiberPoint z, D.e (D.diskPoint z))) :=
    (IsEmbedding.id.prodMap D.b.isEmbedding_probe).comp IsEmbedding.subtypeVal
  simp only [← D.fiberPoint_over_diskPoint] at h
  exact h

/-! ## Absolute and relative forms -/

abbrev P := D.anchors.hol.pl

abbrev absD : DiffCoeffs D.P := D.anchors.hol.absDiff

abbrev unit : (pls D.F).Arrow D.P := D.anchors.unit

lemma abs_allows :
    (absDiffs D.F D.p).Allows D.absD D.unit.toMap :=
  D.anchors.abs_allows

lemma abs_bc (j : D.J) (z : D.Z.obj j) :
    (((D.F.obj j).absDiff D.p).stalk ((D.anchors.obj j).support z)).OmegaBC
      ((D.absD.obj j).stalk z)
      ((D.anchors.obj j).unit.log.stalk z) := by
  exact Diff.OmegaBC.anOs_rel (D.inclusion j z)
    ((D.total.obj j).π.log.stalk ((D.anchors.obj j).support z))
    (.of_bijective Function.bijective_id)

abbrev baseMap (j : D.J) :=
  (D.anchors.obj j).unit.comp (D.F.obj j).π.pl

lemma baseMap_naturality {i j : D.J} (a : i ⟶ j) :
    (D.P.move a).arrow.comp (D.baseMap j).arrow = (D.baseMap i).arrow := by
  change (D.anchors.arrow a).arrow.comp
    ((D.anchors.obj j).unit.arrow.comp (D.F.obj j).π.pl.arrow) = _
  rw [← PLRingSh.Arrow.comp_assoc, D.anchors.arrow_square]
  erw [PLRingSh.Arrow.comp_assoc]
  change (D.anchors.obj i).unit.arrow.comp
    ((D.F.map a).hom.pl.arrow.comp (D.F.obj j).π.pl.arrow) = _
  rw [← LogSch.comp_pl, (D.F.map a).over]
  rfl

def relD : DiffCoeffs D.P where
  obj j := (D.absD.obj j).join (DiffSh.rel (D.baseMap j).log)
  move a := (D.absD.move a).join <|
    DiffSh.allows_rel_square (u := .id _)
      ((D.baseMap_naturality a).trans (PLRingSh.Arrow.comp_id _).symm)

lemma allows_relative : D.absD.Allows D.relD (.id _) :=
  fun _ => DiffSh.join_left _ _

lemma differentialTower (j : D.J) (z : D.Z.obj j) :
    (D.p.family.diff.stalk ((D.F.obj j).π.hom ((D.anchors.obj j).support z))).Tower
      ((D.absD.obj j).stalk z) ((D.relD.obj j).stalk z)
      ((D.baseMap j).log.stalk z) :=
  Diff.tower_join <| (D.abs_allows j z).comp ((D.F.obj j).allows_base D.p _)

lemma omegaBaseChange (j : D.J) (z : D.Z.obj j) :
    ((D.F.obj j).diff.stalk ((D.anchors.obj j).support z)).OmegaBC
      ((D.relD.obj j).stalk z)
      ((D.anchors.obj j).unit.log.stalk z) :=
  ((D.F.obj j).tower D.p _).bc_self (D.differentialTower j z) (D.abs_bc j z)

lemma allows : (diffs D.F).Allows D.relD D.unit.toMap :=
  fun j z => (D.omegaBaseChange j z).allows

def oneForm : D.absD.OneForm :=
  D.abs_allows.pullForm (absForm D.F D.p D.w)

def jet : D.absD.cdga.JetData D.relD.cdga :=
  D.allows_relative.jet D.oneForm

lemma jet_comm : (LogFam.jet D.F D.p D.w).Comm D.jet D.abs_allows.map D.allows.map :=
  DiffCoeffs.Allows.jet_comm _ _ D.abs_allows D.allows rfl

lemma map_baseDifferential (j : D.J) (z : D.Z.obj j) :
    (D.differentialTower j z).abs.omegaMap.toFun (D.w _ ()) = D.oneForm.app j z () :=
  (D.abs_allows j z).omegaMap_comp ((D.F.obj j).allows_base D.p _) (D.w _ ())

lemma regular : D.jet.Regular := by
  intro j z
  change ((D.differentialTower j z).allows.jet (D.oneForm.app j z ())).Regular
  have e := D.map_baseDifferential j z
  rw [← e]
  refine (D.differentialTower j z).jet_regular (D.w _ ()) (D.tr.span _) ?_
  obtain ⟨v, hv⟩ := PeriodRelations.Adelic.GaussManin.OpenDisk.unimod_bc
    (D.abs_bc j z).bc (D.tr.unimodular j _)
  exact ⟨v, (congrArg v e).trans hv⟩

/-! ## Scalars -/

abbrev α := LogSch.spScalars D.R

abbrev αj (j : D.J) := (D.F.obj j).scalarSection D.α

lemma αj_eq (j : D.J) : D.αj j = (D.f j).spSections := by
  have h := (Scheme.Hom.comp_spSections (D.f j) (𝟙 _)).symm
  rw [Category.comp_id] at h
  exact h

def regularFunction (j : D.J) :=
  (D.unit.toMap.app j).ring.sections.comp (D.αj j)

lemma value_regularFunction (j : D.J) (r : D.R) (z : D.Z.obj j) :
    value (D.regularFunction j r z ()) = D.b.eval (D.diskPoint z) r := by
  rw [regularFunction, D.αj_eq]
  refine ((D.anchors.obj j).value_toO ((D.f j).spCoord r) z).trans ?_
  change (D.fiberPoint z).eval ((D.f j).spCoord r) = _
  rw [Scheme.Hom.eval_spCoord]
  change ((D.F.obj j).π.hom.pt (D.fiberPoint z)).toRingHom r = _
  rw [D.fiberPoint_over_diskPoint]
  exact DFunLike.congr_fun (Sp.toRingHom_pt _) _

lemma regularFunction_base (j : D.J) (c : D.k) :
    D.regularFunction j (D.g c) = (D.P.obj j).A.holScalar (D.κ c) := by
  rw [regularFunction, D.αj_eq, RingHom.comp_apply]
  erw [← RingHom.comp_apply (D.f j).spSections D.g,
    ← Scheme.Hom.spSections_comp_map]
  ext z
  have h := (D.π j).anRaw_base (D.inclusion j z) (Sp.raw c)
  rw [Sp.eval_raw, Sp.toRingHom_pt] at h
  exact h

abbrev coordinate (j : D.J) := D.regularFunction j D.t

lemma value_coordinate (j : D.J) (z : D.Z.obj j) :
    value (D.coordinate j z ()) = (D.diskPoint z : ℂ) :=
  (D.value_regularFunction ..).trans (D.b.coord _)

lemma coordinate_mem (j : D.J) (z : D.Z.obj j) :
    value (D.coordinate j z ()) ∈ D.U := by rw [D.value_coordinate]; exact (D.diskPoint z).property

def scalar (j : D.J) := HolFunc.holSection (D.coordinate j) (D.coordinate_mem j)

lemma scalar_X (j : D.J) : D.scalar j (HolFunc.X D.U) = D.coordinate j :=
  HolFunc.holSection_X ..

lemma scalar_eval (j : D.J) (b : HolFunc D.U) (z : D.Z.obj j) :
    D.scalar j b z () = HolFunc.holEval _ (D.coordinate_mem j z) b := by
  rw [scalar]; rfl

lemma value_scalar (j : D.J) (b : HolFunc D.U) (z : D.Z.obj j) :
    value (D.scalar j b z ()) = b (D.diskPoint z) := by
  rw [D.scalar_eval, HolFunc.value_holEval]
  exact congrArg b (Subtype.ext (D.value_coordinate j z))

lemma scalar_complex (j : D.J) (c : ℂ) :
    D.scalar j (algebraMap ℂ _ c) = (D.P.obj j).A.holScalar c := by
  rw [scalar, HolFunc.holSection_algebraMap]

lemma coordinate_naturality {i j : D.J} (a : i ⟶ j) :
    (D.P.move a).ring.sections (D.coordinate j) = D.coordinate i :=
  congrArg (fun q => q.toMap.ring.sections (D.α D.t)) (D.baseMap_naturality a)

lemma scalar_move {i j : D.J} (a : i ⟶ j) (b : HolFunc D.U) :
    (D.P.move a).ring.sections (D.scalar j b) = D.scalar i b := by
  rw [scalar, scalar]
  exact DFunLike.congr_fun (HolFunc.holPull_eq (D.P.move a).ring
    (D.anchors.hol.move_isHol a) (D.coordinate j) (fun z => D.coordinate_mem j _)
    (D.coordinate i) _ (D.coordinate_naturality a)) b

-- This is the scalar compatibility used in relative horizontal lift.
lemma scalar_σ (j : D.J) (r : D.R) :
    (D.unit.toMap.app j).ring.sections (D.αj j r) = D.scalar j (D.σ r) := by
  let φ := (D.scalar j).comp D.σ
  have cp : (D.regularFunction j).comp D.a.poly = φ.comp D.a.poly := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change D.regularFunction j (D.g c) = D.scalar j (D.σ (D.g c))
      have h : D.σ (D.g c) = algebraMap ℂ _ (D.κ c) := HolFunc.ext fun z =>
        (D.b.hol_apply ..).trans (DFunLike.congr_fun (D.b.base z) c)
      rw [h, D.scalar_complex, D.regularFunction_base]
    · change D.coordinate j = D.scalar j (D.σ D.t)
      have h : D.σ D.t = HolFunc.X D.U :=
        HolFunc.ext fun z => (D.b.hol_apply ..).trans (D.b.coord z)
      rw [h, D.scalar_X]
  change D.regularFunction j r = φ r
  ext z
  let ev : (D.P.obj j).A.Sections →+* (D.P.obj j).A z := RingSh.eval _ _ _ ()
  have := HolRing.isLocalRing ((D.P.obj j).A z)
  suffices ev.comp (D.regularFunction j) = ev.comp φ from DFunLike.congr_fun this r
  refine D.a.ét.formallyEtale.formallyUnramified.ext_local (p := value.toRingHom)
    ?_ (RingHom.ext fun x => ?_) (by rw [RingHom.comp_assoc, RingHom.comp_assoc, cp])
  · let := D.a.poly.toAlgebra
    have : Algebra.Etale (Polynomial D.k) D.R := D.a.ét
    exact RingHom.essFiniteType_algebraMap.mpr inferInstance
  · exact (D.value_regularFunction j x z).trans ((D.value_scalar j _ z).trans (D.b.hol_apply ..)).symm

/-! ## Differentiation -/

open HolFunc

lemma coordinate_derivative (j : D.J) (z : D.Z.obj j) :
    ((D.absD.obj j).stalk z).dx (D.coordinate j z ()) =
      D.oneForm.app j z () := by
  rw [← D.map_baseDifferential]
  exact ((D.differentialTower j z).abs.omegaMap_dx (D.α D.t _ ())).symm

lemma scalar_derivative (b : HolFunc D.U) (j : D.J) (z : D.Z.obj j) :
    ((D.absD.obj j).stalk z).dx (D.scalar j b z ()) =
      D.scalar j (derivative b) z () • D.oneForm.app j z () := by
  have e : ((D.absD.obj j).stalk z).dx (D.scalar j b z ()) =
      D.scalar j (derivative b) z () •
      ((D.absD.obj j).stalk z).dx (D.coordinate j z ()) := by
    rw [D.scalar_eval, D.scalar_eval]
    exact Diff.hol_dx_holEval _ _ _ _
  rw [e, D.coordinate_derivative]

lemma relativeScalars : D.relD.Over D.scalar where
  obj j b z := by
    have e := congrArg (D.differentialTower j z).allows.omegaMap (D.scalar_derivative b j z)
    erw [Diff.Allows.omegaMap_dx, LinearMap.map_smulₛₗ, ← D.map_baseDifferential,
      (D.differentialTower j z).zero, smul_zero] at e
    exact e
  move := D.scalar_move

abbrev c : D.relD.cdga.ConstMap (HolFunc D.U) := D.relativeScalars.constMap

def jetDeriv (b : HolFunc D.U) : D.jet.Deriv D.c b (derivative b) :=
  D.allows_relative.jetDeriv D.relativeScalars D.oneForm (D.scalar_derivative b)

/-! ## Cohomology -/

abbrev rel := D.relD.cdga

def arrow : (forms D.F).Arrow D.rel := D.allows.map.arrow

lemma maps : (constMap D.F D.α).Maps D.c D.σ D.arrow :=
  D.allows.maps _ _ _ D.scalar_σ

variable (W : Cell D.J) (i : ℤ)

def H : AddCommGrpCat := D.rel.cx.hcell W i

instance : Module (HolFunc D.U) (D.H W i) :=
  letI : D.rel.cx.Scalar _ := D.c.scalar
  inferInstanceAs (Module (HolFunc D.U) (D.rel.cx.hcell W i))

def connection : AddMonoid.End (D.H W i) := D.jet.conn W i

lemma connection_smul (b : HolFunc D.U) (x : D.H W i) :
    D.connection W i (b • x) = b • D.connection W i x + (derivative b) • x :=
  (D.jetDeriv b).conn_smul D.regular x

attribute [local irreducible] DR hcoeff katz

def comparison :
    letI := drScalar D.F D.α
    hcell D.F W i →ₛₗ[D.σ] D.H W i :=
  letI := drScalar D.F D.α
  letI := (constMap D.F D.α).scalar
  letI := D.c.scalar
  let φ : (forms D.F).cx.hcell W i →ₛₗ[D.σ] D.H W i :=
    { D.arrow.cx.hcell W i with
      map_smul' := D.maps.semilinear.hcell_smul W i }
  φ.comp (hcoeff D.F D.α W i).toLinearMap

lemma comparison_apply (x : hcell D.F W i) :
    letI := drScalar D.F D.α
    letI := (constMap D.F D.α).scalar
    D.comparison W i x = D.arrow.cx.hcell W i (hcoeff D.F D.α W i x) := rfl

lemma connection_comparison (x : hcell D.F W i) :
    letI := drScalar D.F D.α
    D.connection W i (D.comparison W i x) =
      D.comparison W i (katz D.F D.p D.w W i x) := by
  let := drScalar D.F D.α
  let := (constMap D.F D.α).scalar
  rw [D.comparison_apply, D.comparison_apply, hcoeff_katz]
  exact D.jet_comm.conn D.tr.regular D.regular _

end EtaleDiskFamily

end OAI.NumberTheory.Transcendence.IteratedPeriods
