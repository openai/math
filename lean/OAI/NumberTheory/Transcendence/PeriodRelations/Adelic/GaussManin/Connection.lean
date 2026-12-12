module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Variation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSConn
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Log.SmoothPull
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Connection

Mostly adaptations of:
* One/H/IVHS/LineData and Conn
* Geo/Katz/CalibrationProof and LogConn
* Geo/Along/Naive

Base form and derivative; scalar rule; calibration
of the vertex operator by roof; naturality.
Vertex-to-cell compatibility, also filtered Griffiths rule
for the vertex operator.

* `Vtx`: log families
* `pointOp`: ordinary smooth families
* `Family.katz`: calibration
* `cellOp`: cell families with smooth vertices
* `cell_single`: transfer from results at cell operator
  to results at pointOp. Includes a transfer trick at
  cochains for proving things about singletons using
  lemmas on cells mapped from diagram categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory AlgebraicGeometry Polynomial LogFam LogSch Module

variable {K : Type} [Field K]

namespace Loc

section Coord
open KaehlerDifferential
variable {R : Type} [CommRing R] [Algebra K R]
variable (K) in
private def Coord (t : R) : Prop :=
  ∃ b : Basis Unit R Ω[R⁄K], b () = D K R t

variable {t : R}

private theorem Coord.deriv (h : Coord K t) (v : Derivation K R R) (hv : v t = 1)
    (x : R) :
    D K R x = v x • D K R t := by
  obtain ⟨b, hb⟩ := h
  have e : v.liftKaehlerDifferential = b.coord () := by
    apply b.ext
    intro i
    have hv' : v.liftKaehlerDifferential (b ()) = 1 := by simp [hb, hv]
    simpa using hv'
  rw [← hb, ← v.liftKaehlerDifferential_comp_D, e]
  simpa using (b.sum_repr (D K R x)).symm

private lemma Coord.unique (h : Coord K t) :
    ∃! D : Derivation K R R, D t = 1 := by
  obtain ⟨b, hb⟩ := h
  have e : (b.coord ()) (D K R t) = 1 := by simp [← hb]
  refine ⟨(b.coord ()).compDer (D K R), e, fun v hv => Derivation.ext fun x => ?_⟩
  change _ = (b.coord ()) (D K R x)
  rw [Coord.deriv ⟨b, hb⟩ v hv x, map_smul, e, smul_eq_mul, mul_one]

private lemma Coord.dx (h : Coord K t)
    {S : Type} [CommRing S] {P : Prelog S} (diff : Diff P)
    (φ : R →+* S) (hc : ∀ c, diff.dx (φ (algebraMap K R c)) = 0)
    (v : Derivation K R R) (hv : v t = 1)
    (a : R) :
    diff.dx (φ a) = φ (v a) • diff.dx (φ t) := by
  let _ := Module.compHom diff.Omega φ
  let _ := Module.compHom diff.Omega (algebraMap K R)
  have : IsScalarTower K R diff.Omega := .of_algebraMap_smul fun _ _ => rfl
  let g : R →ₗ[K] diff.Omega :=
    ⟨diff.dx.comp φ.toAddMonoidHom, fun c x => by
      change diff.dx (φ (c • x)) = _
      rw [Algebra.smul_def, map_mul, Diff.dx_mul, hc, smul_zero, add_zero]
      rfl⟩
  let f := Derivation.mk' g (fun x y => by
      change diff.dx (φ (x * y)) = _
      rw [map_mul, Diff.dx_mul]
      rfl)
  change f a = v a • f t
  rw [← f.liftKaehlerDifferential_comp_D, h.deriv v hv a, map_smul,
    f.liftKaehlerDifferential_comp_D]

private lemma hasCoord (p : K[X]) : Coord K (coord p) := by
  have : Algebra.FormallyEtale K[X] (Loc p) :=
    .of_isLocalization (Submonoid.powers p)
  let b := (Basis.singleton Unit K[X]).map (polynomialEquiv K).symm
  have hb : b () = D K K[X] X := by simp [b, polynomialEquiv_symm]
  have e := (isBaseChange_of_formallyEtale K K[X] (Loc p)).isBC
  exact ⟨e.basis b, by rw [e.basis_apply, hb, map_D]⟩

end Coord

variable (p : K[X])

lemma derivative :
    ∃! v : Derivation K (Loc p) (Loc p), v (coord p) = 1 := (hasCoord p).unique

abbrev proj := unitsMap (Sp.map (c p))

def dt : (proj p).OneForm :=
  (proj p).family.diff.dx (spScalars _ (coord p))

lemma deriv_const (a : K) :
    HasDeriv (proj p) (dt p) (spScalars _ (c p a)) 0 := by
  rw [← unitsMap_mapSec]
  exact .constBase _

lemma deriv (v : Derivation K (Loc p) (Loc p)) (hv : v (coord p) = 1) (a : Loc p) :
    HasDeriv (proj p) (dt p) (spScalars _ a) (spScalars _ (v a)) := by
  intro x
  exact (hasCoord p).dx _ (((Sp (Loc p)).𝒪.eval _ x ()).comp (spScalars _))
    (fun b => (deriv_const p b x).trans (zero_smul _ _)) v hv a

lemma smooth : Smooth (Sp.map (c p)) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  have : Algebra.Smooth K[X] (Loc p) :=
    .of_isLocalization_Away p
  have : Algebra.Smooth K K[X] := {}
  exact RingHom.smooth_algebraMap.mpr (.comp K K[X] (Loc p))

lemma chart (x : Sp (Loc p)) :
    (Sp.map (c p)).Chart x (fun _ : Unit => spScalars _ (coord p) x ()) := by
  rw [spScalars, Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  apply Sp.chart_map (z := fun _ : Unit => coord p)
  · have := smooth p
    exact (Sp.fp_map_iff _).mp (by infer_instance)
  · rw [c, IsScalarTower.algebraMap_eq K K[X] (Loc p)]
    have he : (pol p).FormallyEtale :=
      RingHom.formallyEtale_algebraMap.mpr
        (.of_isLocalization (Submonoid.powers p))
    exact he.formalChart_polynomial Polynomial.X (by simp)

lemma dt_basis (x : Sp (Loc p)) :
    ∃ b : Basis Unit ((Sp (Loc p)).Os x) ((proj p).family.diff.stalk x).Omega,
      b () = dt p x () := by
  have s : (proj p).IsStrict := unitsMap_strict _
  exact ⟨(proj p).family.strictBasis (s x) (chart p x),
    (proj p).family.strictBasis_apply (s x) (chart p x) ()⟩

lemma bij (x : Sp (Loc p)) :
    Function.Bijective (fun r : (Sp (Loc p)).Os x => r • dt p x ()) := by
  obtain ⟨b, hb⟩ := dt_basis p x
  rw [← hb]
  constructor
  · intro a c h
    simpa using congrArg (b.coord ()) h
  · intro z
    have h := b.sum_repr z
    rw [Fintype.sum_unique] at h
    exact ⟨_,h⟩

lemma dual (x : Sp (Loc p)) :
    ∃ v : ((proj p).family.diff.stalk x).Omega →ₗ[(Sp (Loc p)).Os x] (Sp (Loc p)).Os x,
      v (dt p x ()) = 1 := by
  obtain ⟨b, hb⟩ := dt_basis p x
  exact ⟨b.coord (), by rw [← hb]; simp⟩

variable {p}

lemma square {q : K[X]} {r : Loc p →+* Loc q} (h : LocSub r) :
    unitsMap (Sp.map r) ≫ proj p = proj q ≫ 𝟙 _ := by
  rw [Category.comp_id, proj, ← unitsMap_comp, ← Sp.map_comp,
    show r.comp _ = c q from RingHom.ext h.c]

lemma dt_square {q : K[X]} {r : Loc p →+* Loc q} (h : LocSub r) :
    (allows_square (square h)).omegaMap.sections (dt p) = dt q := by
  rw [dt, DiffSh.Allows.sections_dx, dt]
  congr 1
  exact (unitsMap_mapSec ..).trans (congrArg _ h.u)

end Loc

variable {p q : K[X]} {J : Type} [SmallCategory J] {i : ℤ}

abbrev PL (R : Type) [CommRing R] := LogFam (units (Sp R))

namespace Vtx

abbrev Tr (A : PL (Loc p)) := A.Unimodular (Loc.proj p) (Loc.dt p)

abbrev ord := @MumfordTate.H.IVHS.lg

abbrev along := @MumfordTate.H.IVHS.lgMap

lemma tr {X : SchFT (Loc p)} (sm : Smooth X.π) : Tr (ord X) :=
  unimodular_strict _ _ _ (unitsMap_strict _)
    (Scheme.Hom.smooth_iff_forall_smoothAt.mp sm) (Loc.dual p)

lemma transverse {F : J ⥤ PL (Loc p)} (h : ∀ j, Tr (F.obj j)) :
    Transverse F (Loc.proj p) (Loc.dt p) :=
  ⟨fun x => (Loc.bij p x).surjective, h⟩

open DiffSpace

variable {R S : Type} [CommRing R] [CommRing S] {r : R →+* S}

abbrev Arrow (r : R →+* S) (B : PL S) (A : PL R) := B.Map A (unitsMap (Sp.map r))

abbrev EndArrow := Arrow (RingHom.id R)

section

attribute [local irreducible] derived derivedF incF space Map.space spaceScalar

variable (T : Theory) {A : PL R} {B : PL S}

def M (A : PL R) (i : ℤ) : Type := ((A.evalObj T).H i : Type)

instance (A : PL R) (i : ℤ) : AddCommGroup (M T A i) := by unfold M; infer_instance

instance (A : PL R) (i : ℤ) : Module R (M T A i) :=
  letI := A.evalAction T (spScalars R)
  inferInstanceAs (Module R ((A.evalObj T).H i))

def pull (f : Arrow r B A) (i : ℤ) : M T A i →ₛₗ[r] M T B i :=
  letI := A.evalAction T (spScalars R)
  letI := B.evalAction T (spScalars S)
  (f.eval T).HSemilinear (f.eval_semi T r (unitsMap_mapSec r)) i

abbrev H := M derived (R := R)
abbrev Cut (m : ℤ) := M (derivedF m) (R := R)

def inc (m : ℤ) (A : PL R) (i : ℤ) : Cut m A i →ₗ[R] H A i :=
  letI := A.evalAction derived (spScalars R)
  letI := A.evalAction (derivedF m) (spScalars R)
  ((incF m).app A.space).HLinear ((incF m).linear (A.spaceScalar (spScalars R))) i

lemma pull_inc (f : Arrow r B A) {m : ℤ} (x) :
    pull derived f i (inc m A i x) =
      inc m B i (pull (derivedF m) f i x) :=
  Cx.square_H_apply ((incF m).naturality f.space) x

def single (X : SchFT R) (i : ℤ) : (Cell.single X).HN i ≃ₗ[R] H (ord X) i :=
  MumfordTate.H.IVHS.Full.single X i

open Geo in
lemma single_pull {X : SchFT R} {Y : SchFT S}
    (c : SFT.Cart (Sp.map r) Y X) (x) :
    single Y i ((Cell.Along.singleCart c).pullN i x) =
      pull derived (along c) i (single X i x) := by
  let e := (c.iso (X.cart (Sp.map r))).hom
  let f := (ofSFT (Sp S)).map e
  let g := (naiveCart r).app X
  have eq : ((N S).map e.op).comp ((Nbase r).app (.op X)) =
      (along c).eval derived := by
    refine (derived.map_comp f.space g.space).symm.trans (congrArg derived.map ?_)
    refine (Map.space_comp f g).symm.trans ?_
    exact Map.space_congr (toUnits_ext (c.iso_hom _))
  have a := Cell.Along.pull_singleCart (Nbase r) c
  rw [eq] at a
  exact Cx.square_H_apply a x

end

open MumfordTate.H.IVHS

abbrev one (A : PL R) := (Functor.const Conn.Shape).obj A

lemma Tr.trans {A : PL (Loc p)} (h : Tr A) :
    Transverse (one A) (Loc.proj p) (Loc.dt p) :=
  transverse (fun _ => h)

def diagramMap {A : PL R} {B : PL S} (f : Arrow r B A) :
    DMap (one B) (one A) (unitsMap (Sp.map r)) where
  app _ := f
  naturality := by intros; exact (Category.id_comp _).trans (Category.comp_id _).symm

section
attribute [local irreducible] derived derivedF incF space Map.space spaceScalar katz

local instance (A : PL R) : Cx.ScalarF R (DR (one A)) :=
  drScalar (one A) (spScalars R)

def vertexLinear (F : Conn.Shapeᵒᵖ ⥤ Cx.{0}) (R : Type) [CommRing R]
    [Cx.ScalarF R F] (i : ℤ) :
    ((Conn.W).coh F).H i ≃ₗ[R] (F.obj (.op Conn.pt)).H i :=
  { Conn.vertex F Conn.pt i with
    map_smul' := (Cell.cohSingleIso_linear F R Conn.pt).H_smul }

def v (A : PL R) (i : ℤ) :
    hcell (one A) Conn.W i ≃ₗ[R] H A i :=
  vertexLinear (DR (one A)) R i

lemma v_map {A : PL R} {B : PL S} (f : Arrow r B A) (x) :
    v B i ((diagramMap f).hcell Conn.W i x) = pull derived f i (v A i x) :=
  Conn.vertex_nat (diagramMap f).dr Conn.pt i x

def nabla (A : PL (Loc p)) (i : ℤ) :
    AddMonoid.End (H A i) :=
  Conn.conj (DR (one A)) Conn.pt i
    (katz (one A) (Loc.proj p) (Loc.dt p) Conn.W i)

lemma v_katz (A : PL (Loc p)) (x) :
    v A i (katz (one A) (Loc.proj p) (Loc.dt p) Conn.W i x) =
      nabla A i (v A i x) :=
  (Conn.conj_vertex (DR (one A)) Conn.pt i _ x).symm

attribute [local irreducible] v pull nabla DR DMap.hcell

lemma nabla_pull {A : PL (Loc p)} {B : PL (Loc q)} (h : Tr A) (k : Tr B)
    {r : Loc p →+* Loc q} (hr : LocSub r) (f : Arrow r B A) (x) :
    nabla B i (pull derived f i x) = pull derived f i (nabla A i x) := by
  obtain ⟨x, rfl⟩ := (v A i).surjective x
  rw [← v_map, ← v_katz, ← v_katz, ← v_map,
    DMap.katz_hcell _ (Loc.square hr) (Loc.dt_square hr) (Tr.trans h) (Tr.trans k)]

lemma nabla_smul {A : PL (Loc p)} (h : Tr A)
    (D : Derivation K (Loc p) (Loc p)) (hd : D (coord p) = 1) (a : Loc p) (x) :
    nabla A i (a • x) = a • nabla A i x + D a • x := by
  obtain ⟨x, rfl⟩ := (v A i).surjective x
  rw [← map_smul, ← v_katz, ← v_katz,
    (Tr.trans h).katz_smul (Loc.deriv p D hd a), map_add, map_smul, map_smul]

end

variable {A : PL (Loc p)}

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg

lemma graph' {F : J ⥤ PL (Loc p)} (h : ∀ j, Tr (F.obj j)) (j : J) (i : ℤ) :
    Roof.Graph ((transverse h).regular.good j) (n := i)
      (Conn.conj (DR F) j i (katz F (Loc.proj p) (Loc.dt p) (Cell.single j) i)) :=
  Conn.graphCoeffs (transverse h).regular j i

lemma graph (h : Tr A) (i : ℤ) :
    Roof.Graph ((Tr.trans h).regular.good Conn.pt) (n := i) (nabla A i) :=
  graph' (F := one A) (fun _ => h) Conn.pt i

lemma griffiths (h : Tr A) (m : ℤ) (x) :
    nabla A i (inc m A i x) ∈ LinearMap.range (inc (m-1) A i) :=
  (graph h i).transverse m x

lemma graph_unique {S : Site} {A B : CDGASh S} {D : A.JetData B} {g : D.Good} {d d'}
    (h : Roof.Graph g (n := i) d) (h' : Roof.Graph g (n := i) d') (x) :
    d x = d' x := by
  obtain ⟨x, rfl⟩ := (h.regular.qiso.rg i).surjective x
  rw [h.eq, h'.eq]

lemma vertex_katz {F : J ⥤ PL (Loc p)} (h : ∀ j, Tr (F.obj j)) (j : J) (x) :
    Conn.vertex (DR F) j i (katz F (Loc.proj p) (Loc.dt p) (Cell.single j) i x) =
      nabla (F.obj j) i (Conn.vertex (DR F) j i x) := by
  refine (Conn.conj_vertex (DR F) j i _ x).symm.trans ?_
  exact graph_unique (graph' h j i) (graph (h j) i) (Conn.vertex (DR F) j i x)

end Vtx

open DiffSpace

section Change

variable {R : Type} [CommRing R]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

def pullOp (e : M ≃ₗ[R] N) (d : AddMonoid.End N) : AddMonoid.End M :=
  (e.symm.toLinearMap.toAddMonoidHom.comp d).comp e.toLinearMap.toAddMonoidHom

lemma map_pullOp (e : M ≃ₗ[R] N) (d : AddMonoid.End N) (x) :
    e (pullOp e d x) = d (e x) := e.apply_symm_apply _

lemma pullOp_symm (e : M ≃ₗ[R] N) (d : AddMonoid.End N) (x) :
    pullOp e d (e.symm x) = e.symm (d x) := by
  apply e.injective; rw [map_pullOp, e.apply_symm_apply, e.apply_symm_apply]

def Leibniz (p : K[X]) {M : Type*} [AddCommGroup M] [Module (Loc p) M] (d : AddMonoid.End M) :
    Prop :=
  ∀ D : Derivation K (Loc p) (Loc p), D (coord p) = 1 →
    ∀ (a : Loc p) x, d (a • x) = a • d x + D a • x

lemma Leibniz.pull [Module (Loc p) M] [Module (Loc p) N] (e : M ≃ₗ[Loc p] N)
    {d : AddMonoid.End N} (h : Leibniz p d) :
    Leibniz p (pullOp e d) := by
  intro D hd a x
  apply e.injective
  simp only [map_pullOp, map_add, map_smul, h D hd]

end Change

def pointOp (X : SchFT (Loc p)) (i : ℤ) : AddMonoid.End ((Cell.single X).HN i) :=
  pullOp (Vtx.single X i) (Vtx.nabla _ i)

lemma point_leibniz {X : SchFT (Loc p)} (sm : Smooth X.π) (i : ℤ) :
    Leibniz p (pointOp X i) :=
  .pull _ (Vtx.nabla_smul (Vtx.tr sm))

namespace Family

variable {d : ℕ} (F G : Family qbar d)

abbrev op : AddMonoid.End F.DR := pointOp F.space d

section

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg

-- The criterion compares jet maps on the cohomology of a single vertex.
set_option maxHeartbeats 800000 in
private structure Criterion
    {R : Type} [CommRing R] (A : J ⥤ PL R) (j : J)
    {T : LogSch} (p : units (Sp R) ⟶ T) (w : p.OneForm)
    (i : ℤ) {M : Type} (g : Vtx.H (A.obj j) i → M)
    (d : M → M) : Prop where
  reg : ((jet A p w).obj j).Regular
  eq (x) : d (g (reg.good.p.rg.H i x)) = g (reg.good.q.rg.H i x)

private lemma criterion_general (A : J ⥤ PL (Loc p)) (j : J)
    (t : ∀ j, Vtx.Tr (A.obj j)) (i : ℤ)
    {M : Type} (g : Vtx.H (A.obj j) i → M) (d : M → M)
    (e : ∀ x, d (g x) = g (Vtx.nabla (A.obj j) i x)) :
    Criterion A j (Loc.proj p) (Loc.dt p) i g d where
  reg := (Vtx.transverse t).regular j
  eq x := (e _).trans (congrArg g ((Vtx.graph (t j) i).eq x))

private lemma criterion :
    Criterion (F.diagram ⋙ ofSFT _) pt F.proj (Loc.dt F.D) d
      (F.singleIso.inv.H d) F.op :=
  criterion_general (F.diagram ⋙ ofSFT _) pt (fun _ => Vtx.tr F.smooth) d
    (Vtx.single F.space d).symm F.op (pullOp_symm (Vtx.single F.space d) _)

private lemma reg : (F.Jet (Loc.dt F.D)).Regular := F.criterion.reg

lemma katz : F.Katz (Loc.dt F.D) F.op where
  derivative := Loc.derivative F.D
  value := Loc.deriv F.D
  basis := Loc.bij F.D
  regular := F.reg
  p_stalk := F.reg.qiso
  p_iso := F.reg.qiso.rg _
  scalar := point_leibniz F.smooth d
  roof := F.criterion.eq

end

end Family

attribute [local irreducible] derived space Map.space spaceScalar

lemma single_point {X : SchFT (Loc p)} (x) :
    Vtx.single X i (pointOp X i x) = Vtx.nabla _ _ (Vtx.single X i x) :=
  map_pullOp (Vtx.single X i) _ _

lemma point_natural {X : SchFT (Loc p)} {Y : SchFT (Loc q)}
    (sx : Smooth X.π) (sy : Smooth Y.π)
    {r : Loc p →+* Loc q} (hr : LocSub r)
    (c : SFT.Cart (Sp.map r) Y X) (x) :
    pointOp Y i ((Cell.Along.singleCart c).pullN i x) =
      (Cell.Along.singleCart c).pullN i (pointOp X i x) := by
  apply (Vtx.single Y i).injective
  rw [single_point, Vtx.single_pull, Vtx.single_pull, single_point]
  exact Vtx.nabla_pull (Vtx.tr sx) (Vtx.tr sy) hr _ _

lemma Family.op_natural {d : ℕ} (F G : Family qbar d)
    {r : F.R →+* G.R} (hr : LocSub r)
    (c : SFT.Cart (Sp.map r) G.space F.space) (x) :
    G.op (F.spN c x) = F.spN c (F.op x) :=
  point_natural F.smooth G.smooth hr c x

/-- Connection on cell cohomology. -/
def cellOp (W : Cell J) (F : J ⥤ SchFT (Loc p)) (i : ℤ) :
    AddMonoid.End ((W.map F).HN i) :=
  pullOp (W.mapN F i) (katz (F ⋙ ofSFT _) (Loc.proj p) (Loc.dt p) W i)

lemma cell_katz (W : Cell J) (F : J ⥤ SchFT (Loc p)) (x) :
    W.mapN F i (cellOp W F i x) =
      katz (F ⋙ ofSFT _) (Loc.proj p) (Loc.dt p) W i (W.mapN F i x) :=
  map_pullOp (W.mapN F i) _ _

lemma cell_transverse {F : J ⥤ SchFT (Loc p)} (sm : ∀ j, Smooth (F.obj j).π) :
    Transverse (F ⋙ ofSFT _) (Loc.proj p) (Loc.dt p) :=
  Vtx.transverse (fun j => Vtx.tr (sm j))

attribute [local irreducible] katz

lemma cell_leibniz (W : Cell J) (F : J ⥤ SchFT (Loc p)) (sm : ∀ j, Smooth (F.obj j).π)
    (i : ℤ) : Leibniz p (cellOp W F i) :=
  .pull (W.mapN F i) (fun D hd a => (cell_transverse sm).katz_smul (Loc.deriv p D hd a))

section Single

variable {C : Type*} [Category* C]

lemma single_induction (F : J ⥤ C) (j : J) (G : Cᵒᵖ ⥤ Cx.{0})
    (P : ∀ W : Cell C, (W.coh G ⟶ G.obj (.op (F.obj j))) → Prop)
    (h : P ((Cell.single j).map F)
      (((Cell.single j).cohMapIso F G).hom ≫ (Cell.cohSingleIso (F.op ⋙ G) j).hom)) :
    P (Cell.single _) (Cell.cohSingleIso G (F.obj j)).hom := by
  suffices aux : ∀ d de dd,
      let W := Cell.mk Unit (fun _ => 0) (fun _ => F.obj j) d de dd
      ∀ (g : W.coh G ⟶ G.obj (.op (F.obj j))),
        (∀ i x, g.f i x = x.val () i) → P W g →
        P (Cell.single _) (Cell.cohSingleIso G (F.obj j)).hom from
    aux _ ((Cell.single j).map F).d_deg ((Cell.single j).map F).dd _
      (fun _ _ => rfl) h
  intro d de dd
  have e : d = fun _ _ => 0 := funext fun a => funext fun b => de a b (by decide)
  subst d
  intro _ g hg hp
  have e : g = (Cell.cohSingleIso G (F.obj j)).hom := by
    ext; exact hg _ _
  subst g
  exact hp

lemma single_induction_H (F : J ⥤ C) (j : J) (G : Cᵒᵖ ⥤ Cx.{0}) (i : ℤ)
    (P : ∀ W : Cell C, ((W.coh G).H i → (G.obj (.op (F.obj j))).H i) → Prop)
    (h : P _ ((Cell.cohSingleIso (F.op ⋙ G) j).hom.H i ∘
      ((Cell.single j).cohMapIso F G).hom.H i)) :
    P _ ((Cell.cohSingleIso G (F.obj j)).hom.H i) := by
  apply single_induction F j G (fun W g => P W (g.H i))
  rw [Cx.comp_eq, Cx.Hom.comp_H]
  exact h

abbrev atVertex {R : Type} [CommRing R] (F : J ⥤ SchFT R) (j : J) (i : ℤ) :
    hcell (F ⋙ ofSFT _) (Cell.single j) i ≃+ Vtx.H (Vtx.ord (F.obj j)) i :=
  MumfordTate.H.IVHS.Conn.vertex (DR (F ⋙ ofSFT _)) j i

lemma vertex_induction {R : Type} [CommRing R] (F : J ⥤ SchFT R) (j : J) (i : ℤ)
    (P : ∀ W : Cell (SchFT R), (W.HN i → Vtx.H (Vtx.ord (F.obj j)) i) → Prop)
    (h : P _ (atVertex F j i ∘ (Cell.single j).mapN F i)) :
    P _ (Vtx.single (F.obj j) i) :=
  single_induction_H F j (Geo.N _) i P h

attribute [local irreducible] pointOp cellOp Cell.mapN Vtx.single Vtx.nabla

lemma cell_single (F : J ⥤ SchFT (Loc p)) (sm : ∀ j, Smooth (F.obj j).π)
    (j : J) (i : ℤ)
    (P : ∀ X : Cell (SchFT (Loc p)), AddMonoid.End (X.HN i) → Prop)
    (hp : P _ (cellOp (Cell.single j) F i)) :
    P _ (pointOp (F.obj j) i) := by
  let D := Vtx.nabla (Vtx.ord (F.obj j)) i
  obtain ⟨d, h, e⟩ := vertex_induction F j i
    (fun W g => ∃ d, P W d ∧ ∀ x, g (d x) = D (g x))
    ⟨_, hp, fun x => by
      rw [Function.comp_apply, cell_katz]
      exact Vtx.vertex_katz (F := F ⋙ ofSFT _) (fun j => Vtx.tr (sm j)) j
        ((Cell.single j).mapN F i x)⟩
  have eq : pointOp (F.obj j) i = d := by
    ext x
    apply (Vtx.single (F.obj j) i).injective
    rw [single_point]
    exact (e x).symm
  exact eq ▸ h

end Single

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
