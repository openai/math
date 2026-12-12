module

public import OAI.NumberTheory.Transcendence.Geo.Katz.DiskSpec
public import OAI.NumberTheory.Transcendence.Geo.Katz.Anchor
public import OAI.NumberTheory.Transcendence.Geo.Katz.AbsBC

/-!
# Analytic relative forms in the disk comparison

Packaging the data for the comparison, we construct absolute and
relative forms on the disk. They are compatible with algebraic ones.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace OAI.NumberTheory.Transcendence.Katz

open LogFam

structure Disk where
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
  proj : ∀ j, IsProjective (F.obj j).π.hom
  adm : ∀ j, (F.obj j).Admissible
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
  ball : ∃ z r, 0 < r ∧ (U : Set ℂ) = Metric.ball z r
  disk : QC.IsDiskMap κ g t σ
  e : C(U, S.X.pt ℂ)
  he : ∀ z, s.pt (e z) = QC.diskPt σ z

namespace Disk

attribute [instance] field ring cat iso

open Analytic HolRing

variable (D : Disk)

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
  have h : Continuous (fun z : D.Z.obj j => z.val) := continuous_subtype_val
  exact h.fst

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
    (D.tower j z).abs.omegaMap.toFun (D.w ((D.F.obj j).π.hom ((D.L.obj j).support z)) ()) =
      D.oneForm.app j z () :=
  (D.abs_allows j z).omegaMap_comp ((D.F.obj j).allows_base D.p _)
    (D.w ((D.F.obj j).π.hom ((D.L.obj j).support z)) ())

lemma regular : D.jet.Regular := by
  intro j z
  change ((D.tower j z).allows.jet (D.oneForm.app j z ())).Regular
  have e := D.tower_map_w j z
  rw [← e]
  refine (D.tower j z).jet_regular (D.w _ ()) (D.tr.span _) ?_
  obtain ⟨v, hv⟩ := unimod_bc (D.abs_bc j z).bc (D.tr.unimodular j ((D.L.obj j).support z))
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

open Diff in
lemma _root_.OAI.NumberTheory.Transcendence.Diff.hol_dx_holEval
    {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A] (P : Prelog A)
    {U : Opens ℂ} (x : A) (hx : value x ∈ U) (b : HolFunc U) :
    (hol P).dx (holEval x hx b) = holEval x hx (derivative b) • (hol P).dx x := by
  rw [holEval_apply, hol_dx_op, Fintype.sum_unique, holEval_apply]
  · congr 1
    apply op_congr
    have he := (continuous_apply ()).continuousAt
      (x := value ∘ (fun _ : Unit => x))
    filter_upwards [he (U.isOpen.mem_nhds hx)] with y hy
    let L : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
    have hz := (b.hasDerivAt ⟨_, hy⟩).comp_hasFDerivAt y L.hasFDerivAt
    rw [pd_eq, fn_of_mem _ hy]
    change fderiv ℂ (b.fn ∘ L) y _ = _
    rw [hz.fderiv]
    simp [L]
  · exact analyticAt_fn_single b _ hx

lemma coord_deriv (j : D.J) (z : D.Z.obj j) :
    ((D.absD.obj j).stalk z).dx (D.coord j z ()) =
      D.scalar j (D.σ D.d) z () • D.oneForm.app j z () := by
  rw [← D.scalar_σ, ← D.tower_map_w]
  let q : D.S.X := (D.F.obj j).π.hom ((D.L.obj j).support z)
  let f := (D.tower j z).abs
  have he := congrArg f.omegaMap.toFun (D.deriv q)
  exact (f.omegaMap_dx ((D.α D.t) q ())).symm.trans
    (he.trans (f.omegaMap.map_smulₛₗ ((D.α D.d) q ()) (D.w q ())))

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
  let := drScalar D.F D.α
  let := (constMap D.F D.α).scalar
  rw [D.compare_apply, D.compare_apply, hcoeff_katz]
  exact D.jet_comm.conn D.tr.regular D.regular _

end Disk

end OAI.NumberTheory.Transcendence.Katz

namespace OAI.NumberTheory.Transcendence

namespace CDGACoeffs.ConstMap

variable {J : Type*} [Category* J] {S : Sites J} {T : Sites J}
  {A : CDGACoeffs S} {B : CDGACoeffs T}
  {R R' : Type*} [CommRing R] [CommRing R']
  {c : A.ConstMap R} {d : B.ConstMap R'}
  {f : R →+* R'} {u : A.Arrow B} (W : Cell J) (i : ℤ)

lemma Maps.single_hcell (h : c.Maps d f u) (x : S.H W R i) :
    u.cx.hcell W i (c.single.arrow.hcell W i x) =
      d.single.arrow.hcell W i (u.base.contra W i f.toAddMonoidHom x) := by
  rw [← AddMonoidHom.comp_apply, ← Coeffs.Arrow.hcell_comp, h.single,
    Coeffs.Arrow.hcell_comp]; rfl

end CDGACoeffs.ConstMap

namespace Analytic.PLCoeffs

variable {J : Type*} [Category* J] {Z : J ⥤ TopCat.{0}}

lemma abs_over (P : PLCoeffs Z) : P.absDiff.Over (fun i => (P.pl.obj i).A.holScalar) where
  obj _ _ _ := Diff.hol_dx_const _ _
  move a b := DFunLike.congr_fun (RingSh.Map.IsHol.holScalar (P.move_isHol a)) b

end Analytic.PLCoeffs

namespace Katz.Disk

variable (D : Disk) (W : Cell D.J) (i : ℤ)

def betti : W.HSh D.Z ℂ i →+ D.H W i :=
  (D.c.single.arrow.hcell W i).comp ((Sites.Map.id _).contra W i
    (algebraMap ℂ (HolFunc D.U)).toAddMonoidHom)

lemma conn_betti (x : W.HSh D.Z ℂ i) : D.conn W i (D.betti W i x) = 0 := by
  have h : D.L.hol.abs_over.constMap.Maps D.c (algebraMap ℂ (HolFunc D.U))
      D.jet.π.arrow :=
    D.quot.maps _ _ _ (fun j c => (D.scalar_complex j c).symm)
  have e : D.betti W i x = D.jet.π.arrow.cx.hcell W i
      (D.L.hol.abs_over.constMap.single.arrow.hcell W i x) :=
    (h.single_hcell W i x).symm
  rw [e, CDGACoeffs.Map.arrow_cx, ← CDGACoeffs.Map.cxHom_arrow,
    Coeffs.Hom.hcell_arrow]
  exact CDGACoeffs.JetData.conn_horizontal D.regular _

/-! ## Coordinates -/

open LogFam

attribute [local irreducible] DR katz H

@[implicit_reducible]
def algScalar : Cx.ScalarF D.R (DR D.F) := drScalar D.F D.α

attribute [local instance] algScalar

structure BC : Prop where
  iso : IsBC D.σ (D.compare W i)

variable {D W i} {ι : Type} [Fintype ι]

namespace BC

variable (h : D.BC W i) (b : HBasis D.F D.α W i ι)

def basis : Module.Basis ι (HolFunc D.U) (D.H W i) := h.iso.basis b

omit [Fintype ι] in
lemma basis_apply (l : ι) : h.basis b l = D.compare W i (b l) :=
  h.iso.basis_apply b l

lemma coeff_compare (l : ι) (x : hcell D.F W i) :
    (h.basis b).coord l (D.compare W i x) = D.σ (b.repr x l) := by
  classical
  calc
    _ = (h.basis b).coord l (D.compare W i (∑ j, b.repr x j • b j)) := by
      rw [b.sum_repr]
    _ = _ := by
      simp only [map_sum, LinearMap.map_smulₛₗ, ← h.basis_apply b]
      simp [Finsupp.single_apply]

def solution (x : W.HSh D.Z ℂ i) (l : ι) : HolFunc D.U :=
  (h.basis b).coord l (D.betti W i x)

lemma expansion (x : W.HSh D.Z ℂ i) :
    (∑ l, h.solution b x l • D.compare W i (b l)) = D.betti W i x := by
  simp only [← h.basis_apply b]
  exact (h.basis b).sum_repr _

lemma horizontal (x : W.HSh D.Z ℂ i) (l : ι) :
    D.σ D.d * HolFunc.derivative (h.solution b x l) +
      ∑ m, D.σ (b.repr (katz D.F D.p D.w W i (b m)) l) * h.solution b x m = 0 := by
  classical
  have e := D.conn_betti W i x
  rw [← h.expansion b, map_sum] at e
  have he := congrArg ((h.basis b).coord l) e
  simp only [D.conn_smul, D.conn_compare, map_sum, map_add, map_smul, map_zero,
    h.coeff_compare, Finset.sum_add_distrib, smul_eq_mul] at he
  rw [add_comm]
  simpa [Finsupp.single_apply, apply_ite, mul_comm] using he

lemma congr (x : W.HSh D.Z ℂ i) (y : hcell D.F W i)
    (q : HolFunc D.U) (z : D.H W i)
    (e : D.betti W i x - D.compare W i y = q • z) (l : ι) :
    q ∣ h.solution b x l - D.σ (b.repr y l) := by
  have he := congrArg ((h.basis b).coord l) e
  rw [map_sub, h.coeff_compare, map_smul] at he
  exact ⟨_, he⟩

end BC

end Katz.Disk

end OAI.NumberTheory.Transcendence
