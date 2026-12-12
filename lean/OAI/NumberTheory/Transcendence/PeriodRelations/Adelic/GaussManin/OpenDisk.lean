module

public import OAI.NumberTheory.Transcendence.Geo.Katz.Fiber

/-!
# Analytic relative forms over an open disk

Copy-adaptation of Geo/Katz/{Disk,Fiber}. There
the `Katz.Disk` interface bundles projectivity up-front.
We need exactly the machinery here without projectivity
(also no shape assumption on the open set). Since we keep
the earlier interfaces intact, this file provides the
corresponding constructions on `OpenDisk` (data like `Disk`
but without projectivity)
and reuses unchanged code directly where it doesn't
depend on that interface (e.g. `Katz.Fiber`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open Katz

open LogFam

structure OpenDisk where
  k : Type
  [field : Field k]
  R : Type
  [ring : CommRing R]
  S : LogSch
  p : S ⟶ LogSch.units (Sp k)
  w : p.OneForm
  J : Type
  [cat : SmallCategory J]
  F : J ⥤ LogFam S
  h : ∀ j, IsSFT (F.obj j).π.hom
  tr : Transverse F p w
  smooth : ∀ j, Smooth ((F.obj j).π.hom ≫ p.hom)
  s : S.X ⟶ Sp R
  [iso : IsIso s]
  g : k →+* R
  t : R
  d : R
  base : s ≫ Sp.map g = p.hom
  deriv : HasDeriv p w (s.spSections t) (s.spSections d)
  κ : k →+* ℂ
  U : Opens ℂ
  σ : R →+* HolFunc U
  disk : QC.IsDiskMap κ g t σ
  e : C(U, S.X.pt ℂ)
  he : ∀ z, s.pt (e z) = QC.diskPt σ z

namespace OpenDisk

attribute [instance] field ring cat iso

open Analytic HolRing

variable (D : OpenDisk)

abbrev Z := toSFT D.F D.h ⋙ SFT.anProbe D.e

abbrev pt := Sp.pt D.κ

abbrev total := D.F ⋙ post D.p

abbrev π (j : D.J) : (D.F.obj j).X ⟶ Sp D.k := (D.F.obj j).π.hom ≫ D.p.hom

abbrev f (j : D.J) : (D.F.obj j).X ⟶ Sp D.R := (D.F.obj j).π.hom ≫ D.s

lemma f_base (j : D.J) : D.f j ≫ Sp.map D.g = D.π j := by
  rw [f, Category.assoc, D.base]

lemma disk' : QC.IsDiskMap D.pt.toRingHom D.g D.t D.σ := by
  simpa [pt] using D.disk

lemma e_base (z : D.U) : D.p.hom.pt (D.e z) = D.pt := by
  rw [← D.base, Scheme.pt.pt_comp, D.he, D.disk.diskPt_base]

def x {j : D.J} (z : D.Z.obj j) : (D.F.obj j).X.pt ℂ := z.val.1

def y {j : D.J} (z : D.Z.obj j) : D.U := z.val.2

lemma xy {j : D.J} (z : D.Z.obj j) : (D.F.obj j).π.hom.pt (D.x z) = D.e (D.y z) :=
  z.property

lemma f_pt {j : D.J} (z : D.Z.obj j) :
    (D.f j).pt (D.x z) = QC.diskPt D.σ (D.y z) := by
  rw [f, Scheme.pt.pt_comp, D.xy, D.he]

lemma pt_x {j : D.J} (z : D.Z.obj j) : (D.π j).pt (D.x z) = D.pt := by
  rw [π, Scheme.pt.pt_comp, D.xy, D.e_base]

lemma continuous_x (j : D.J) : Continuous (D.x (j := j)) := by
  change Continuous (fun z : {p : (D.F.obj j).X.pt ℂ × D.U //
    (D.F.obj j).π.hom.pt p.1 = D.e p.2} => z.val.1)
  exact continuous_subtype_val.fst

def incl (j : D.J) : C(D.Z.obj j, (D.π j).An D.pt) :=
  ⟨fun z => ⟨D.x z, D.pt_x z⟩, (D.continuous_x j).subtype_mk _⟩

@[implicit_reducible]
def L : Anchors D.total D.pt D.Z where
  obj j := ⟨D.incl j⟩
  move _ _ := rfl

lemma incl_mem (j : D.J) (z : D.Z.obj j) :
    D.incl j z ∈ QC.diskOpens (D.π j) D.pt (D.f j) D.t D.U :=
  (D.disk'.mem_diskOpens_diskPt (D.f_base j) _).mpr ⟨_, (D.f_pt z).symm⟩

lemma range_incl (j : D.J) :
    Set.range (D.incl j) = (QC.diskOpens (D.π j) D.pt (D.f j) D.t D.U : Set _) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (D.incl_mem j)) ?_
  intro a ha
  obtain ⟨b, hb⟩ := (D.disk'.mem_diskOpens_diskPt (D.f_base j) _).mp ha
  have : (D.F.obj j).π.hom.pt a.val = D.e b := by
    rw [f, Scheme.pt.pt_comp, ← D.he] at hb
    exact D.s.pt_injective hb.symm
  exact ⟨⟨(a.val, b), this⟩, rfl⟩

lemma isOpenEmbedding_incl (j : D.J) : IsOpenEmbedding (D.incl j) := by
  refine ⟨?_, D.range_incl j ▸ (QC.diskOpens ..).isOpen⟩
  apply IsEmbedding.of_comp (D.incl j).continuous
    (g := fun z => (z.val, (D.f j).pt z.val))
    (continuous_subtype_val.prodMk ((D.f j).continuous_pt.comp continuous_subtype_val))
  have h : IsEmbedding (fun z : D.Z.obj j => (D.x z, QC.diskPt D.σ (D.y z))) :=
    (IsEmbedding.id.prodMap D.disk.isEmbedding_diskPt).comp IsEmbedding.subtypeVal
  simp only [← D.f_pt] at h
  exact h

/-! ## Absolute and relative forms -/

abbrev P := D.L.hol.pl

abbrev absD : DiffCoeffs D.P := D.L.hol.absDiff

abbrev unit : (pls D.F).Arrow D.P := D.L.unit

lemma abs_allows :
    (absDiffs D.F D.p).Allows D.absD D.unit.toMap :=
  D.L.abs_allows

lemma abs_bc (j : D.J) (z : D.Z.obj j) :
    (((D.F.obj j).absDiff D.p).stalk ((D.L.obj j).support z)).OmegaBC
      ((D.absD.obj j).stalk z)
      ((D.L.obj j).unit.log.stalk z) := by
  exact Diff.OmegaBC.anOs_rel (D.incl j z)
    ((D.total.obj j).π.log.stalk ((D.L.obj j).support z))
    (.of_bijective Function.bijective_id)

abbrev baseMap (j : D.J) :=
  (D.L.obj j).unit.comp (D.F.obj j).π.pl

lemma baseMap_move {i j : D.J} (a : i ⟶ j) :
    (D.P.move a).arrow.comp (D.baseMap j).arrow = (D.baseMap i).arrow := by
  change (D.L.arrow a).arrow.comp
    ((D.L.obj j).unit.arrow.comp (D.F.obj j).π.pl.arrow) = _
  rw [← PLRingSh.Arrow.comp_assoc, D.L.arrow_square]
  erw [PLRingSh.Arrow.comp_assoc]
  change (D.L.obj i).unit.arrow.comp
    ((D.F.map a).hom.pl.arrow.comp (D.F.obj j).π.pl.arrow) = _
  rw [← LogSch.comp_pl, (D.F.map a).over]
  rfl

def relD : DiffCoeffs D.P where
  obj j := (D.absD.obj j).join (DiffSh.rel (D.baseMap j).log)
  move a := (D.absD.move a).join <|
    DiffSh.allows_rel_square (u := .id _)
      ((D.baseMap_move a).trans (PLRingSh.Arrow.comp_id _).symm)

lemma quot : D.absD.Allows D.relD (.id _) :=
  fun _ => DiffSh.join_left _ _

lemma tower (j : D.J) (z : D.Z.obj j) :
    (D.p.family.diff.stalk ((D.F.obj j).π.hom ((D.L.obj j).support z))).Tower
      ((D.absD.obj j).stalk z) ((D.relD.obj j).stalk z)
      ((D.baseMap j).log.stalk z) :=
  Diff.tower_join <| (D.abs_allows j z).comp ((D.F.obj j).allows_base D.p _)

lemma bc (j : D.J) (z : D.Z.obj j) :
    ((D.F.obj j).diff.stalk ((D.L.obj j).support z)).OmegaBC
      ((D.relD.obj j).stalk z)
      ((D.L.obj j).unit.log.stalk z) :=
  ((D.F.obj j).tower D.p _).bc_self (D.tower j z) (D.abs_bc j z)

lemma allows : (diffs D.F).Allows D.relD D.unit.toMap :=
  fun j z => (D.bc j z).allows

def oneForm : D.absD.OneForm :=
  D.abs_allows.pullForm (absForm D.F D.p D.w)

def jet : D.absD.cdga.JetData D.relD.cdga :=
  D.quot.jet D.oneForm

lemma jet_comm : (LogFam.jet D.F D.p D.w).Comm D.jet D.abs_allows.map D.allows.map :=
  DiffCoeffs.Allows.jet_comm _ _ D.abs_allows D.allows rfl

private lemma unimod_bc {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommMonoid M] [AddCommMonoid N] [Module A M] [Module B N]
    {f : A →+* B} {g : M → N} (h : IsBC f g)
    {w : M} (hw : ∃ v : M →ₗ[A] A, v w = 1) :
    ∃ u : N →ₗ[B] B, u (g w) = 1 := by
  obtain ⟨v, hv⟩ := hw
  obtain ⟨u, hu⟩ := h.exists_lift (f.toSemilinearMap.comp v)
  exact ⟨u, (hu w).trans <| (congrArg f hv).trans (map_one _)⟩

lemma tower_map_w (j : D.J) (z : D.Z.obj j) :
    (D.tower j z).abs.omegaMap.toFun (D.w _ ()) = D.oneForm.app j z () :=
  (D.abs_allows j z).omegaMap_comp ((D.F.obj j).allows_base D.p _) (D.w _ ())

lemma regular : D.jet.Regular := by
  intro j z
  change ((D.tower j z).allows.jet (D.oneForm.app j z ())).Regular
  have e := D.tower_map_w j z
  rw [← e]
  refine (D.tower j z).jet_regular (D.w _ ()) (D.tr.span _) ?_
  obtain ⟨v, hv⟩ := unimod_bc (D.abs_bc j z).bc (D.tr.unimodular j _)
  exact ⟨v, (congrArg v e).trans hv⟩

/-! ## Scalars -/

abbrev α := D.s.spSections

abbrev αj (j : D.J) := (D.F.obj j).scalarSection D.α

def scalar (j : D.J) : HolFunc D.U →+* (D.P.obj j).A.Sections :=
  QC.diskSections (D.L.obj j).rho (D.incl_mem j)

lemma over_f (j : D.J) :
    (D.L.obj j).toO.LiesOver D.σ (D.f j).spSections (D.scalar j) :=
  D.disk'.liesOver (D.L.obj j).rho (D.f_base j) (D.incl_mem j)

lemma αj_eq (j : D.J) : D.αj j = (D.f j).spSections :=
  (Scheme.Hom.comp_spSections _ _).symm

lemma scalar_σ (j : D.J) (r : D.R) :
    (D.unit.toMap.app j).ring.sections (D.αj j r) = D.scalar j (D.σ r) := by
  rw [D.αj_eq]
  exact DFunLike.congr_fun (D.over_f j) r

def coord (j : D.J) : (D.P.obj j).A.Sections :=
  (D.unit.toMap.app j).ring.sections (D.αj j D.t)

lemma scalar_X (j : D.J) : D.scalar j (HolFunc.X D.U) = D.coord j := by
  rw [← D.disk.map_coord, ← D.scalar_σ]; rfl

lemma value_coord (j : D.J) (z : D.Z.obj j) :
    value (D.coord j z ()) = (D.y z : ℂ) := by
  rw [coord, D.αj_eq]
  refine ((D.L.obj j).value_toO ((D.f j).spCoord D.t) z).trans ?_
  change (D.x z).eval ((D.f j).spCoord D.t) = _
  rw [Scheme.Hom.eval_spCoord, D.f_pt, D.disk.diskPt_coord]

lemma coord_mem (j : D.J) (z : D.Z.obj j) :
    value (D.coord j z ()) ∈ D.U := by rw [D.value_coord]; exact (D.y z).property

lemma scalar_eq (j : D.J) :
    D.scalar j = HolFunc.holSection (D.coord j) (D.coord_mem j) := by
  refine QC.diskSections_eq _ (D.L.obj j).rho_isHol (D.incl_mem j) _ _ ?_
  rw [coord, D.αj_eq]
  rfl

lemma scalar_eval (j : D.J) (b : HolFunc D.U) (z : D.Z.obj j) :
    D.scalar j b z () = HolFunc.holEval _ (D.coord_mem j z) b := by
  rw [D.scalar_eq]; rfl

lemma value_scalar (j : D.J) (b : HolFunc D.U) (z : D.Z.obj j) :
    value (D.scalar j b z ()) = b (D.y z) := by
  rw [D.scalar_eval, HolFunc.value_holEval]
  exact congrArg b (Subtype.ext (D.value_coord j z))

lemma scalar_complex (j : D.J) (c : ℂ) :
    D.scalar j (algebraMap ℂ _ c) = (D.P.obj j).A.holScalar c := by
  rw [D.scalar_eq, HolFunc.holSection_algebraMap]

lemma coord_move {i j : D.J} (a : i ⟶ j) :
    (D.P.move a).ring.sections (D.coord j) = D.coord i :=
  congrArg (fun q => q.toMap.ring.sections (D.α D.t)) (D.baseMap_move a)

lemma scalar_move {i j : D.J} (a : i ⟶ j) (b : HolFunc D.U) :
    (D.P.move a).ring.sections (D.scalar j b) = D.scalar i b := by
  rw [D.scalar_eq, D.scalar_eq]
  exact DFunLike.congr_fun (HolFunc.holPull_eq (D.P.move a).ring
    (D.L.hol.move_isHol a) (D.coord j) (fun z => D.coord_mem j _)
    (D.coord i) _ (D.coord_move a)) b

/-! ## Differentiation -/

open HolFunc

lemma coord_deriv (j : D.J) (z : D.Z.obj j) :
    ((D.absD.obj j).stalk z).dx (D.coord j z ()) =
      D.scalar j (D.σ D.d) z () • D.oneForm.app j z () := by
  rw [← D.scalar_σ, ← D.tower_map_w]
  have he := congrArg (D.tower j z).abs.omegaMap.toFun (D.deriv _)
  exact ((D.tower j z).abs.omegaMap_dx _).symm.trans
    (he.trans (LinearMap.map_smulₛₗ (D.tower j z).abs.omegaMap _ _))

lemma scalar_deriv (b : HolFunc D.U) (j : D.J) (z : D.Z.obj j) :
    ((D.absD.obj j).stalk z).dx (D.scalar j b z ()) =
      D.scalar j (D.σ D.d * derivative b) z () • D.oneForm.app j z () := by
  have e : ((D.absD.obj j).stalk z).dx (D.scalar j b z ()) =
      D.scalar j (derivative b) z () •
      ((D.absD.obj j).stalk z).dx (D.coord j z ()) := by
    rw [D.scalar_eval, D.scalar_eval]
    exact Diff.hol_dx_holEval _ _ _ _
  rw [e, D.coord_deriv, ← mul_smul, mul_comm, map_mul]
  rfl

lemma «over» : D.relD.Over D.scalar where
  obj j b z := by
    have e := congrArg (D.tower j z).allows.omegaMap (D.scalar_deriv b j z)
    erw [Diff.Allows.omegaMap_dx, LinearMap.map_smulₛₗ, ← D.tower_map_w,
      (D.tower j z).zero, smul_zero] at e
    exact e
  move := D.scalar_move

abbrev c : D.relD.cdga.ConstMap (HolFunc D.U) := D.over.constMap

def jetDeriv (b : HolFunc D.U) : D.jet.Deriv D.c b (D.σ D.d * derivative b) :=
  D.quot.jetDeriv D.over D.oneForm (D.scalar_deriv b)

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

def conn : AddMonoid.End (D.H W i) := D.jet.conn W i

lemma conn_smul (b : HolFunc D.U) (x : D.H W i) :
    D.conn W i (b • x) = b • D.conn W i x + (D.σ D.d * derivative b) • x :=
  (D.jetDeriv b).conn_smul D.regular x

attribute [local irreducible] DR hcoeff katz

def compare :
    letI := drScalar D.F D.α
    hcell D.F W i →ₛₗ[D.σ] D.H W i :=
  letI := drScalar D.F D.α
  letI := (constMap D.F D.α).scalar
  letI := D.c.scalar
  let φ : (forms D.F).cx.hcell W i →ₛₗ[D.σ] D.H W i :=
    { D.arrow.cx.hcell W i with
      map_smul' := D.maps.semilinear.hcell_smul W i }
  φ.comp (hcoeff D.F D.α W i).toLinearMap

lemma compare_apply (x : hcell D.F W i) :
    letI := drScalar D.F D.α
    letI := (constMap D.F D.α).scalar
    D.compare W i x = D.arrow.cx.hcell W i (hcoeff D.F D.α W i x) := rfl

lemma conn_compare (x : hcell D.F W i) :
    letI := drScalar D.F D.α
    D.conn W i (D.compare W i x) =
      D.compare W i (katz D.F D.p D.w W i x) := by
  let _ := drScalar D.F D.α
  let _ := (constMap D.F D.α).scalar
  rw [D.compare_apply, D.compare_apply, hcoeff_katz]
  exact D.jet_comm.conn D.tr.regular D.regular _

end OpenDisk

namespace OpenDisk

variable (D : OpenDisk) (W : Cell D.J) (i : ℤ)

def betti : W.HSh D.Z ℂ i →+ D.H W i :=
  (D.c.single.arrow.hcell W i).comp ((Sites.Map.id _).contra W i
    (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom)

@[implicit_reducible]
def algScalar : Cx.ScalarF D.R (DR D.F) := drScalar D.F D.α

end OpenDisk

open Analytic Geo

namespace OpenDisk

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  DR DMap.hcell hcoeff OpenDisk.compare Fiber.compare

attribute [local instance] algScalar

open CategoryTheory.Functor (whiskerLeft)

variable (D : OpenDisk)

abbrev sft := toSFT D.F D.h

def ev (z : D.U) {v : D.S.X.pt ℂ} (h : D.e z = v) :
    D.sft ⋙ SFT.anFunctor v ⟶ D.Z :=
  whiskerLeft D.sft <|
    whiskerLeft (SFT.anOver _) (Betti.SpaceOver.ev D.e z h)

abbrev B (W : Cell D.J) (i : ℤ) := (W.map D.sft).probeB D.e ℂ i

lemma mapS_evB {W : Cell D.J} {i : ℤ} (z : D.U) {v : D.S.X.pt ℂ}
    (h : D.e z = v) (x : D.B W i) :
    W.mapS D.sft _ ℂ i ((W.map D.sft).evB ℂ i D.e z h x) =
      W.natS ℂ i (D.ev z h) (W.mapS D.sft _ ℂ i x) :=
  W.mapS_natS D.sft ℂ i _ x

abbrev valPt := Sp.pt (RingHom.id ℂ)

structure Special where
  z : D.U
  u : LogSch.units (Sp ℂ) ⟶ D.S
  Y : D.J ⥤ SchFT ℂ
  a : DMap (Y ⋙ ofSFT _) D.F u
  c : SFT.CartNat u.hom Y D.sft
  hc : ∀ j, (c.app j).hom = (a.app j).hom.hom
  hz : u.hom.pt valPt = D.e z

namespace Special

variable {D} (s : D.Special)

def k : Fiber.an (.id _) s.Y ⟶ D.Z :=
  s.c.an s.hz ≫ D.ev s.z rfl

lemma k_val (j : D.J) (x : (Fiber.an (.id _) s.Y).obj j) :
    D.x (s.k.app j x) = (s.a.app j).hom.hom.pt x.val := by
  rw [← s.hc]; rfl

lemma compatible :
    D.L.Compatible s.k ((cmp (.id _) s.Y).comp s.a.plsMap.arrow) :=
  Anchors.compatible_cmp _ _ D.L s.a
    (by
      change (s.u.hom ≫ D.p.hom).pt valPt = D.pt
      rw [Scheme.pt.pt_comp, s.hz, D.e_base])
    s.k s.k_val

abbrev Q := fiber (.id _) s.Y

abbrev lift := s.compatible.lift

lemma comp_allows :
    (diffs D.F).Allows s.Q.absDiff (s.lift.comp D.unit.toMap) :=
  ((cmp_allows _ _).comp s.a.allows).congr s.compatible.lift_unit.symm

lemma lift_allows : D.relD.Allows s.Q.absDiff s.lift := by
  have h : D.absD.Allows s.Q.absDiff s.lift :=
    PLCoeffs.abs_allows s.compatible.lift_isHol
  intro j
  refine DiffSh.allows_join (h j) (DiffSh.allows_rel ?_ ?_)
  · exact fun b => (s.comp_allows j).const (DiffSh.rel_const _ b)
  · exact fun b => (s.comp_allows j).logConst (DiffSh.rel_logConst _ b)

def arrow : D.rel.Arrow (Fiber.fc (.id _) s.Y) :=
  s.lift_allows.map.arrow

lemma square :
    s.arrow.comp D.arrow =
      (Fiber.arrow (.id _) s.Y).comp s.a.formsMap.arrow :=
  (s.lift_allows.comp_congr D.allows s.comp_allows rfl).trans
    ((cmp_allows _ _).comp_congr s.a.allows s.comp_allows s.compatible.lift_unit.symm).symm

open HolRing

lemma scalar (j : D.J) (b : HolFunc D.U) :
    (s.lift.app j).ring.sections (D.scalar j b) =
      (s.Q.pl.obj j).A.holScalar (b s.z) := by
  refine HolSheaf.sections_ext (X := (s.Y.obj j).π.An valPt) (fun x => ?_)
  let y : (Fiber.an (.id _) s.Y).obj j := x
  exact ((s.compatible.lift_isHol j y).value_apply _).trans
    ((D.value_scalar j b (s.k.app j x)).trans (value.commutes (b s.z)).symm)

lemma maps : D.c.Maps (Fiber.c (.id _) s.Y) (HolFunc.eval s.z).toRingHom s.arrow :=
  s.lift_allows.maps _ _ _ s.scalar

variable (W : Cell D.J) (i : ℤ)

def eval : D.H W i →ₛₗ[(HolFunc.eval s.z).toRingHom] Fiber.H (.id _) s.Y W i :=
  letI := D.c.scalar
  letI := (Fiber.c (.id _) s.Y).scalar
  { s.arrow.cx.hcell W i with map_smul' := s.maps.semilinear.hcell_smul W i }

lemma eval_compare (x : hcell D.F W i) :
    s.eval W i (D.compare W i x) = Fiber.compare (.id _) s.Y W i (s.a.hcell W i x) := by
  let _ := (constMap D.F D.α).scalar
  let _ := (Fiber.ac s.Y).scalar
  rw [D.compare_apply, Fiber.compare_apply, hcoeff_hcell D.α]
  have e := congrArg (fun q => q.cx.hcell W i) s.square
  simp only [CDGACoeffs.Arrow.comp_cx, Coeffs.Arrow.hcell_comp] at e
  exact DFunLike.congr_fun e (hcoeff D.F D.α W i x)

lemma eval_betti (x : W.HSh D.Z ℂ i) :
    s.eval W i (D.betti W i x) = Fiber.betti (.id _) s.Y W i
      ((topSites.preMap s.k).restrict W ℂ i x) := by
  have he : (HolFunc.eval s.z).toRingHom.toAddMonoidHom.comp
      (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom = AddMonoidHom.id ℂ :=
    AddMonoidHom.ext (HolFunc.eval s.z).commutes
  refine (s.maps.single_hcell W i ((Sites.Map.id _).contra W i
    (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom x)).trans ?_
  rw [← Sites.Map.contra_comp_apply, Sites.Map.id_comp, he, ← Sites.Map.restrict_eq]
  rfl

end Special

end OpenDisk

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
