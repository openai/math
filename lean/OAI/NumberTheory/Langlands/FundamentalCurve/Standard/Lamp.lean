module

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Satake

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Listen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Change

/-!
# Supplements to the harmonic results and Satake reconstruction

* Coherence formulas on harmonic sheaves
* Satake in row coordinates
* Reconstruction measurements in sheet frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via
open Pseudo
variable {k : Type} [Field k] [Points k]
variable {C : Type} [SmallCategory C] {P : Pseudo k C} {i j l : C}

namespace Songbook
variable (U : Songbook P)
theorem mapping_id (X) (x) :
    (mapping U (𝟙 i) X).omap (((node U i).hom (P.unit X)).omap x) = x := by
  refine Eq.trans ?_ (Deco.omap_id _ x)
  rw [← Deco.Hom.omap_comp]
  congr 2
  simp

theorem mapping_comp (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h) (X x) :
    (mapping U h X).omap (((node U l).hom (P.mult f g e X)).omap x) =
    (mapping U f X).omap ((mapping U g _).omap x) := by
  rw [← Deco.Hom.omap_comp,← Deco.Hom.omap_comp]
  congr 2
  simp

end Songbook
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Canvas

open Songbook Shape _root_.Filter Topology
variable {C : Canvas k} {i j : Timed}
variable (H₀ : Harmonic C.K)
variable {U : C.Scorebook} {L : C.Card}

open Polynomial Matrix
open scoped ComplexConjugate
variable [GalCompact C.K] {F : Type} [Field F] [NumberField F] {η : ClosureHom ℚ F}
variable (v : FinPlace F) (X : HilbRep (ZF C.K η)) [FiniteDimensional ℂ X]
  (b : OrthonormalBasis ι ℂ X)

omit [Points k] in
include b in
private lemma direct (h : X.Unitary) (z : ZF C.K η) :
    ((X.ρ z⁻¹).toLinearMap.charpoly.roots.map conj) =
      (X.ρ z).toLinearMap.charpoly.roots := by
  let c : ℂ →+* ℂ := conj
  have e (w) : (X.ρ w).toLinearMap.charpoly = (X.mat b w).charpoly :=
    (LinearMap.charpoly_toMatrix _ _).symm
  have m : X.mat b z = ((X.mat b z⁻¹).map c)ᵀ := by
    ext i j
    simp only [HilbRep.mat,transpose_apply,map_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
    change inner ℂ _ _ = conj (inner ℂ _ _)
    rw [inner_conj_symm]
    have : ∀ x y, inner ℂ (X.ρ z x) (X.ρ z y) = _ :=
      LinearIsometry.inner_map_map ⟨_,h z⟩
    simp only [OrthonormalBasis.coe_toBasis,ContinuousLinearMap.coe_coe]
    rw [← this (X.ρ z⁻¹ (b i))]
    change _ = inner ℂ ((X.ρ z * X.ρ z⁻¹) (b i)) _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [e,e,m,charpoly_transpose,charpoly_map]
  exact (Splits.roots_map (IsAlgClosed.splits _) c).symm
variable {a : C.Here (KF C.K η) i} {b₂ : C.Here (KF C.K η) j} (d : ok j.obj i.obj)
  (V : TimedVerse a ι) (R : TimedVerse b₂ Unit)
variable [Stabilizers C.K] (w : C.World)
variable [Fintype (Leaves (KF C.K η))] [DecidableEq (Leaves (KF C.K η))]
  [Reading.Law H₀] (D : Audition U L (sound H₀))
include D w

/-- Satake reconstruction with row itself as the coefficient input.
Returns the roots on arithmetic Frobenius (any one; see `nonempty_frobs`). -/
theorem radio {S : Cof} (hi : i.obj = right S)
    (h : CoeffFor X b V) (hu : X.Unitary) (hv : v.p ∈ S.val)
    (r : SignLine R (pointSign v)) {z} (hz : z ∈ frobs C.K η v) :
    (Reading.decode v (measurement U L V)
      (measurement U L (twisted (earlier V d b₂) R))).map conj =
        (X.ρ z).toLinearMap.charpoly.roots := by
  rw [satake H₀ v X b d V R w D hi h hu hv r hz]
  exact direct X b hu z

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Monitor
open CategoryTheory Sites Forms Via
open Songbook Shape
variable {k : Type} [Field k]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Canvas
variable {C : Canvas k} {i j : Timed}
section
variable {D D' : Display k} {S : Type} {P : Sheet D S}
private theorem line_mul (a b M N) :
    scaleLine (a*b) (M*N) = scaleLine a (ι := ι) M * scaleLine b N :=
  Units.ext (by simp only [scaleLine, Units.val_mul, Matrix.mul_apply]; simp; rw [smul_smul,mul_comm])

def lineUp {X : Type} [TopologicalSpace X]
    (F : C(X, S → FrameGL ι)) (G : C(X, S → FrameGL Unit)) : C(X, S → FrameGL ι) :=
  ⟨fun x s => scaleLine (G x s) (F x s),continuous_pi fun s =>
    continuous_scaleLine ((continuous_apply s).comp G.continuous)
      ((continuous_apply s).comp F.continuous)⟩

def lamp (B : SheetBundle P ι) (E : SheetBundle P Unit) : SheetBundle P ι where
  mat f := lineUp (B.mat f) (E.mat f)
  mat_id X x s := by
    simp [lineUp]
    exact Units.ext (by simp [scaleLine])
  mat_comp _ _ _ _ := by simp [lineUp,line_mul]

variable {B B' : SheetBundle P ι} {E E' : SheetBundle P Unit}

def lampGauge (g : B.Gauge B') (u : E.Gauge E') : (lamp B E).Gauge (lamp B' E') where
  val X := lineUp (g.val X) (u.val X)
  natural _ _ _ := by simp [lamp,lineUp,← line_mul,u.natural,g.natural]
def gaugePull (a : B.Gauge B') (F : DisplayMap D' D) : (B.pull F).Gauge (B'.pull F) where
  val X := a.val (F.obj X)
  natural f x s := by
    have e := a.natural (F.map f) x s
    rw [locMap_map] at e
    exact e

def gaugeReindex {Q : Sheet D S} (a : B.Gauge B') (r : SheetMap Q P) :
    (B.reindex r).Gauge (B'.reindex r) where
  val X := ⟨fun x t => a.val X x (r.val X x t),
    continuous_pi fun t => continuous_read (a.val X).continuous ((r.locally X).comp (· t))⟩
  natural _ _ _ := by simp [r.natural, SheetBundle.reindex, a.natural]

end

variable {A : OpenSubgroup C.K} (L : C.Card)

abbrev lensSheets (a : C.Here A i) := a.sheets.withTime (Disc Time)
abbrev lensLeaf (a : C.Here A i) := ((Card.onTime L).T i).push (lensSheets a)
abbrev lensKit (a : C.Here A i) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  SheetBundle (lensLeaf L a) ι

abbrev radioPanel {a : C.Here A i} (V : TimedVerse a ι) : lensKit L a ι :=
  V.bundle _

theorem panel_twisted {a : C.Here A i} (V : TimedVerse a ι) (R : TimedVerse a Unit) :
    radioPanel L (twisted V R) = lamp (radioPanel L V) (radioPanel L R) := rfl
section
variable {a : C.Here A i} {b : C.Here A j} (f : i ⟶ j)

abbrev lensMap := (C.span.flowQuot Shape.flow).map f

def sameBooks (a : C.Here A i) (b : C.Here A j) :
    SheetMap (lensLeaf L a)
      (((Card.onTime L).T i).push ((lensSheets b).comp ((Card.onTime L).forward f))) :=
  SheetEquivariance.sheet (f := id)
    (fun g x => by change a.sheets g.1 x = _; rw [← a.sheets_pull f.base.ok b]; rfl) _

/-- Comparison of the covers, via label comparison. -/
def bookcase (a : C.Here A i) (b : C.Here A j) :
    SheetMap (lensLeaf L a) ((lensLeaf L b).pull (lensMap f)) :=
  (SheetMap.change ((Card.onTime L).sheet f (lensSheets b))).comp (sameBooks L f a b)

def firstLamp (a : C.Here A i) (B : lensKit L b ι) : lensKit L a ι :=
  (B.pull (lensMap f)).reindex (bookcase L f a b)

def firstPanel (V : TimedVerse b ι) :
    (radioPanel L (earlier V f.base.ok a)).Gauge (firstLamp L f a (radioPanel L V)) :=
  gaugeReindex ((Card.onTime L).bundle f V) (sameBooks L f a b)
def lampPanel {B : lensKit L b ι} {E : lensKit L a Unit}
    {V : TimedVerse b ι} {R : TimedVerse a Unit}
    (u : (radioPanel L V).Gauge B) (v : (radioPanel L R).Gauge E) :
    (radioPanel L (twisted (earlier V f.base.ok a) R)).Gauge
      (lamp (firstLamp L f a B) E) :=
  lampGauge ((gaugeReindex (gaugePull u (lensMap f)) (bookcase L f a b)).comp
    (firstPanel L f V)) v
end

variable [Points k]
variable {U : C.Scorebook}
variable [Fintype (Leaves A)] [DecidableEq (Leaves A)]

def shortWave {S : Cof} (e) {a : C.Here A ⟨right S⟩} (B : lensKit L a ι) :=
  Sample (C.mechanism ⟨right S⟩) ((rightMarks C.span S e).native True) B.flat

theorem panelWave [HaveOmega k] (h : Rightful C.span U)
    {S : Cof} (e) {a : C.Here A ⟨right S⟩} {V : TimedVerse a ι}
    {B : lensKit L a ι} (g : (radioPanel L V).Gauge B) :
    shortWave L e B (Strong U L V) (measurement U L V) := by
  unfold shortWave
  refine Sample.change g.hom.flat g.symm.hom.flat ?_ ?_ ?_
  · rw [radioPanel,SheetRep.bundle_flat]
    exact sample_native U L h S e V
  · intro X p; rw [← SheetBundle.Hom.comp_val, ← SheetBundle.Hom.comp_flat,g.iso.1,
      SheetBundle.Hom.id_flat,SheetBundle.Hom.id_val]
  · intro X p; rw [← SheetBundle.Hom.comp_val, ← SheetBundle.Hom.comp_flat,g.iso.2,
      SheetBundle.Hom.id_flat,SheetBundle.Hom.id_val]

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
