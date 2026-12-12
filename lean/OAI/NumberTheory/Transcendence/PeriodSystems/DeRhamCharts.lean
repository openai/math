module

public import OAI.NumberTheory.Transcendence.PeriodSystems.MarkedPairFamily
public import OAI.NumberTheory.Transcendence.PeriodSystems.FramedSystems
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvatureProof
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectionDescent
import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalBaseChange

/-!
# De Rham charts of marked pair families

A chart on an affine probe has bases of the actual fiber cohomology,
Hodge projectors and a connection. Compatibility records comparison,
Griffiths transversality, regular singularities and functoriality.
Probe morphisms induce maps on differentials and transitions of charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry CategoryTheory Module Matrix Groups
open IteratedPeriods
open scoped Matrix.Norms.Elementwise

variable {W : MarkedBase} {K L : IntermediateField ℚ ℂ}
  {k l : Type} [Field k] [Field l]

namespace AffineProbe

/-- Field-valued point of a probe, above y. -/
structure PointOver (P : AffineProbe W K) (y : W.model.X.pt k) where
  hom : P.A →+* k
  point_eq : P.f.pt (Sp.pt hom) = y

variable {P : AffineProbe W K} {Q : AffineProbe W L}
  {y : W.model.X.pt k}

def Hom.mapPointOver (g : P.Hom Q) (p : P.PointOver y) : Q.PointOver y where
  hom := p.hom.comp g.r
  point_eq := by
    refine Eq.trans ?_ p.point_eq
    rw [← g.over, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]

def pointOverOfLift (P : AffineProbe W K) (v : P.LiftedPoint) : P.PointOver (W.coveringPoint (P.lift v)).val :=
  ⟨(P.eval v).toRingHom, (P.coveringPoint v).symm⟩

def pointOver (P : AffineProbe W K) (a : P.A →+* k) : P.PointOver (P.f.pt (Sp.pt a)) := ⟨a, rfl⟩

theorem PointOver.map_eq (p : P.PointOver y) (u : k →+* l)
    {z : W.model.X.pt l} (q : P.PointOver z) (h : u.comp p.hom = q.hom) :
    y.map u = z := by
  calc
    _ = (P.f.pt (Sp.pt p.hom)).map u := congrArg (·.map u) p.point_eq.symm
    _ = z := by rw [← Scheme.pt.pt_map, Sp.pt_map, h, q.point_eq]

theorem PointOver.map_eq_cover (p : P.PointOver y) (s : k →+* ℂ) (v : P.LiftedPoint)
    (h : s.comp p.hom = (P.eval v).toRingHom) :
    y.map s = (W.coveringPoint (P.lift v)).val :=
  p.map_eq s (P.pointOverOfLift v) h

end AffineProbe

variable {n : Type}

/-- de Rham data in a trivialization on a probe.
Matrices in the specified frame (F by projectors);
fiber frames in actual cohomology, over arbitrary
field-valued points admitting complex embeddings. -/
structure DeRhamChart (E : MarkedPairFamily W n) (P : AffineProbe W K) where
  basis {k : Type} [Field k] (s : k →+* ℂ) {y : W.model.X.pt k}
    (p : P.PointOver y) (x : E.Fiber y) :
    Basis n k (x.cell.HD E.degree)
  F : ℤ → Matrix n n P.A
  connection : Matrix n n Ω[P.A⁄K]

namespace DeRhamChart

variable {E : MarkedPairFamily W n} {P : AffineProbe W K}
  (B : DeRhamChart E P)

def frames (s : k →+* ℂ) {y : W.model.X.pt k} (p : P.PointOver y)
    (x : E.Fiber y) (v : P.LiftedPoint) (h : s.comp p.hom = (P.eval v).toRingHom) :
    x.cell.Frames s E.degree n where
  b := x.basis s (P.lift v) (p.map_eq_cover s v h)
  d := B.basis s p x

variable [DecidableEq n] [Fintype n]

def RealizesHodgeFiltration (X : RSys ⊤ HT n) (a : P.A →+* ℂ) : Prop :=
  ∀ j, X.dRSub (X.F id j) = LinearMap.range ((B.F j).map a).mulVecLin

variable (X : P.Frame n)

/-- B gives the actual comparison X, horizontal and analytic;
fiber formation compatible with BC fieldInclusion change of embedding. -/
structure IsCompatible : Prop where
  /-- Projectors (take i=j), giving a descending filtration. -/
  descending (i j : ℤ) : i ≤ j → B.F i * B.F j = B.F j
  bounds : ∃ i j, B.F i = 1 ∧ B.F j = 0
  /-- Independent of the auxiliary s. -/
  cong {k : Type} [Field k] (s t : k →+* ℂ)
    {y : W.model.X.pt k} (p : P.PointOver y) (x : E.Fiber y) :
    B.basis s p x = B.basis t p x
  baseChange {k l : Type} [Field k] [Field l]
    (s : k →+* ℂ) (t : l →+* ℂ) (u : k →+* l)
    {y : W.model.X.pt k} {z : W.model.X.pt l}
    (p : P.PointOver y) (q : P.PointOver z) (h : u.comp p.hom = q.hom)
    (x : E.Fiber y) (w : E.Fiber z) (j : n) :
    (x.baseChange w u (p.map_eq u q h)).pullD E.degree (B.basis s p x j) = B.basis t q w j
  reads {k : Type} [Field k] (s : k →+* ℂ) {y : W.model.X.pt k}
    (p : P.PointOver y) (x : E.Fiber y) (v : P.LiftedPoint) (h : s.comp p.hom = (P.eval v).toRingHom) :
    (B.frames s p x v h).arch ⊤ = X v
  /-- Compatibility with Hodge filtrations even at conjugate
  embeddings. Test with arbitrary completion of the de Rham
  frame (see also Frames.ofD). -/
  flags {k : Type} [Field k] (s : k →+* ℂ) {y : W.model.X.pt k}
    (p : P.PointOver y) (x : E.Fiber y) (r : x.cell.Frames s E.degree n) :
    r.d = B.basis s p x → B.RealizesHodgeFiltration (r.arch ⊤) (s.comp p.hom)
  flat : ZeroCurvature K P.A B.connection
  transverse : IteratedPeriods.IsGriffithsTransverse K P.A B.connection B.F
  rs : HasRegularSingularities K P.A B.connection
  fits : IsHorizontalOnDisks P.eval (fun v => (X v).P.val) B.connection
  cont : Continuous (fun v => (X v).P.val)

namespace IsCompatible

variable {B X}

theorem idem (h : B.IsCompatible X) (i : ℤ) : IsIdempotentElem (B.F i) :=
  h.descending i i le_rfl

/-- F matches at every view. -/
theorem flag (h : B.IsCompatible X) (v : P.LiftedPoint) : B.RealizesHodgeFiltration (X v) (P.eval v).toRingHom := by
  let p := P.pointOverOfLift v
  let x := E.fiber (W.coveringPoint (P.lift v)).val
  rw [← h.reads (.id ℂ) p x v rfl]
  exact h.flags (.id ℂ) p x _ rfl

/-- Analytic comparison on holomorphic plots. -/
theorem analyticAt (h : B.IsCompatible X)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    {g : U → P.LiftedPoint} {z : U} (hg : IsAnalyticCoordinateParametrization P.eval g z) :
    AnalyticAt ℂ (fun w => (X (g w)).P.val) z :=
  h.fits.analyticAt hg h.cont

end IsCompatible

end DeRhamChart

/-! ## Pullback of forms and transition matrices -/

open KaehlerDifferential Groups Matrix

variable {W : MarkedBase} {K L M : IntermediateField ℚ ℂ}
  {P : AffineProbe W K} {Q : AffineProbe W L} {R : AffineProbe W M}

namespace AffineProbe.Hom

variable (g : P.Hom Q)

/-- Pull back Kähler differentials along the probe morphism. -/
def mapDifferentials : Ω[Q.A⁄L] →ₛₗ[g.r] Ω[P.A⁄K] := by
  letI := g.r.toAlgebra
  letI := (fieldInclusion g.le).toAlgebra
  letI := ((algebraMap K P.A).comp (fieldInclusion g.le)).toAlgebra
  haveI : IsScalarTower L K P.A := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L Q.A P.A := .of_algebraMap_eq fun a => (g.comm a).symm
  let m := KaehlerDifferential.map L K Q.A P.A
  exact
    { m with
      map_smul' := fun a b => (map_smul m a b).trans
        (IsScalarTower.algebraMap_smul P.A a _).symm }

lemma mapDifferentials_D (a : Q.A) : g.mapDifferentials (D L Q.A a) = D K P.A (g.r a) := by
  let := g.r.toAlgebra
  let := (fieldInclusion g.le).toAlgebra
  let := ((algebraMap K P.A).comp (fieldInclusion g.le)).toAlgebra
  have : IsScalarTower L K P.A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L Q.A P.A := .of_algebraMap_eq fun a => (g.comm a).symm
  exact map_D L K Q.A P.A a

lemma mapDifferentials_trans (h : Q.Hom R) (w : Ω[R.A⁄M]) :
    (g.trans h).mapDifferentials w = g.mapDifferentials (h.mapDifferentials w) := by
  have : w ∈ Submodule.span R.A (Set.range (D M R.A)) := by rw [span_range_derivation]; trivial
  induction this using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [mapDifferentials_D, mapDifferentials_D, mapDifferentials_D]
    rfl
  | zero => simp
  | add _ _ _ _ e e' => simp only [map_add, e, e']
  | smul a w _ e =>
    rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, e]
    rfl

lemma horizontal_mapDifferentials {n : Type} [Fintype n] {ω : Matrix n n Ω[Q.A⁄L]}
    {C : Q.LiftedPoint → Matrix n n ℂ} (h : IsHorizontalOnDisks Q.eval C ω) :
    IsHorizontalOnDisks P.eval (C ∘ g.map) (ω.map g.mapDifferentials) := by
  let := g.r.toAlgebra
  let := (fieldInclusion g.le).toAlgebra
  let := ((algebraMap K P.A).comp (fieldInclusion g.le)).toAlgebra
  have : IsScalarTower L K P.A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L Q.A P.A := .of_algebraMap_eq fun a => (g.comm a).symm
  have : IsScalarTower L K ℂ := .of_algebraMap_eq fun _ => rfl
  exact h.baseChange g.continuous (fun t a => (g.eval_map t a).symm)

end AffineProbe.Hom

namespace DeRhamChart

variable {n : Type} [DecidableEq n] [Fintype n] {E : MarkedPairFamily W n}

/-- Transition matrix on P **from** the frame on Q pulled back along g
**to** the frame on P, mapping coordinate columns. -/
structure Transition
    (g : P.Hom Q)
    (X : P.Frame n) (Y : Q.Frame n)
    (B : DeRhamChart E P) (C : DeRhamChart E Q) (f : GL n P.A) : Prop where
  changeFrame : AffineProbe.Frame.Changes (Y ∘ g.map) X f
  basis {k : Type} [Field k] (s : k →+* ℂ) {y : W.model.X.pt k} (p : P.PointOver y) (x : E.Fiber y) :
    (B.basis s p x).toMatrix (C.basis s (g.mapPointOver p) x) = f.val.map p.hom
  commutes : IsConnectionMorphism (C.connection.map g.mapDifferentials) B.connection f.val
  forward (i : ℤ) :
    B.F i * (f.val * (C.F i).map g.r) = f.val * (C.F i).map g.r
  backward (i : ℤ) :
    (C.F i).map g.r * ((f⁻¹).val * B.F i) = (f⁻¹).val * B.F i

end DeRhamChart

/-- Pull a de Rham chart back along a morphism of affine probes. -/
def DeRhamChart.pull {E : MarkedPairFamily W n} {K L : IntermediateField ℚ ℂ}
    {P : AffineProbe W K} {Q : AffineProbe W L} (B : DeRhamChart E Q) (g : P.Hom Q) : DeRhamChart E P where
  basis s _ p := B.basis s (g.mapPointOver p)
  F i := (B.F i).map g.r
  connection := B.connection.map g.mapDifferentials

open KaehlerDifferential in
lemma AffineProbe.mapDifferentials_id {K : IntermediateField ℚ ℂ} (P : AffineProbe W K) (w : Ω[P.A⁄K]) :
    (AffineProbe.Hom.id P).mapDifferentials w = w := by
  have : w ∈ Submodule.span P.A (Set.range (D K P.A)) := by rw [span_range_derivation]; trivial
  induction this using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [AffineProbe.Hom.mapDifferentials_D]
    rfl
  | zero => exact map_zero _
  | add _ _ _ _ e e' => rw [map_add, e, e']
  | smul a w _ e => rw [map_smulₛₗ, e]; rfl

lemma DeRhamChart.pull_id {E : MarkedPairFamily W n} {K : IntermediateField ℚ ℂ}
    {P : AffineProbe W K} (B : DeRhamChart E P) : B.pull (.id _) = B := by
  have : B.connection.map (AffineProbe.Hom.id P).mapDifferentials = B.connection := by
    ext; exact P.mapDifferentials_id _
  rw [DeRhamChart.pull, this]
  rfl

end OAI.NumberTheory.Transcendence.PeriodSystems
