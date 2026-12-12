module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Spread
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge

import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Calibration of algebraic de Rham markings

* `Build`: specify sections in a computing chart, test on one
  model of the fiber per field-valued point. In particular one
  can specify de Rham markings via computing cells of smooth
  schemes and sections in relative de Rham cohomology.
* `LogRecipe`: logarithmic version on relative compactifications,
  including evaluation by logarithmic restriction to fibers.
* Conversely `Algebraicity`: after finite algebraic stratification,
  every DFrame is of the indicated kind with smooth computing cell;
  and transitions are algebraic.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Module

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Cell

variable {A B : Type} [CommRing A] [CommRing B]
  {K L : Type} [Field K] [Field L]
  {X Y Z : Cell (SchFT A)} {i : ℤ} {n : Type}

/-! ## Fibers -/

lemma pullN_apply (f : X ⟶ Y) (w : Y.HN i) :
    pullN i f w = (pull (Geo.N A) f).H i w := rfl

lemma pullN_id (w : X.HN i) :
    pullN i (𝟙 _) w = w := by simp [pullN_apply]

lemma pullN_comp (f : X ⟶ Y) (g : Y ⟶ Z) (w : Z.HN i) :
    pullN i (f ≫ g) w = pullN i f (pullN i g w) := by simp [pullN_apply]

lemma pullN_comm {u : A →+* B} {U V : Cell (SchFT B)}
    {x : Along U X (Sp.map u)} {y : Along V Y (Sp.map u)}
    {a : U ⟶ V} {b : X ⟶ Y} (h : x.Comm y a b) (w : Y.HN i) :
    pullN i a (y.pullN i w) = x.pullN i (pullN i b w) :=
  Cx.square_H_apply (h.pull _) w

namespace Fiber
variable {t : A →+* K}

/-- Evaluate a relative section in a fiber. -/
def evalN (x : Fiber X t) (i : ℤ) :
    X.HN i →ₛₗ[t] x.cell.HD i :=
  (x.cell.fromN i).comp (x.π.pullN i)

lemma evalN_comp' {u : A →+* B} (x : Fiber X u)
    {s : B →+* K} (x' : Fiber x.cell s)
    (t : A →+* K) (e : s.comp u = t)
    (w : X.HN i) :
    (x.comp' x' t e).evalN i w = x'.evalN i (x.π.pullN i w) :=
  congrArg _ (x.π.pullN_comp' x'.π t (square _ _ e) w)

lemma evalN_comp {u : A →+* B} (x : Fiber X u)
    {s : B →+* K} (x' : Fiber x.cell s)
    (w : X.HN i) :
    (x.comp x').evalN i w = x'.evalN i (x.π.pullN i w) :=
  evalN_comp' ..

lemma pullD_evalN {u : K →+* L} (x : Fiber X t) (x' : Fiber x.cell u) (w : X.HN i) :
    x'.π.pullD i (x.evalN i w) = (x.comp x').evalN i w :=
  (x'.π.pullD_fromN _).trans (evalN_comp ..).symm

lemma pullD_map_evalN (x : Fiber X t) (y : Fiber Y t) (f : X ⟶ Y) (w : Y.HN i) :
    pullD i (x.map y f) (y.evalN i w) = x.evalN i (pullN i f w) :=
  (pullD_fromN _ _).trans (congrArg _ (pullN_comm (x.comm y f) w))

lemma between (x x' : Fiber X t) (y y' : Fiber Y t) (f : X ⟶ Y) :
    x'.map y' f = x'.map x (𝟙 _) ≫ x.map y f ≫ y.map y' (𝟙 _) := by
  rw [← map_comp, ← map_comp]; simp

lemma computes_of (x x' : Fiber X t) (y y' : Fiber Y t) (f : Y ⟶ X)
    (h : Function.Bijective (pullD i (y.map x f))) :
    Function.Bijective (pullD i (y'.map x' f)) := by
  rw [between y y' x x' f, pullD_comp, pullD_comp]
  exact (pullD_bijective_of_isIso ..).comp (h.comp (pullD_bijective_of_isIso ..))

lemma std_smooth (h : ∀ v, Smooth (X.X v).π) (t : A →+* B) (v) :
    Smooth ((std X t).cell.X v).π :=
  MorphismProperty.of_isPullback ((X.X v).cart (Sp.map t)).pb (h v)

end Fiber

open _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Fiber

/-- Evaluation of a family of sections gives a basis. -/
def FramesAt (η : n → X.HN i) {t : A →+* K} (x : Fiber X t) : Prop :=
  ∃ b : Basis n K (x.cell.HD i), ∀ j, b j = x.evalN i (η j)

lemma FramesAt.of {η : n → X.HN i} {t : A →+* K} {x : Fiber X t}
    (h : FramesAt η x) (x' : Fiber X t) : FramesAt η x' := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b.map (.ofBijective _ (pullD_bijective_of_isIso i (x'.map x (𝟙 _)))), fun j => ?_⟩
  rw [Basis.map_apply, hb]
  simpa [pullN_id] using x'.pullD_map_evalN x (𝟙 _) (η j)

/-! ## Criterion -/

/-- Using relative cohomology classes in a computing chart. -/
def Build (f : Y ⟶ X) (η : n → Y.HN i) : Prop :=
  ∀ {K : Type} [Field K] (_ : K →+* ℂ) (t : A →+* K),
    ∃ (x : Fiber X t) (y : Fiber Y t),
      Function.Bijective (pullD i (y.map x f)) ∧ FramesAt η y

/-- A given marking is represented in a given chart. -/
structure DFrame.Shows (r : DFrame X i n) (f : Y ⟶ X) (η : n → Y.HN i) : Prop where
  computes {K : Type} [Field K] (s : K →+* ℂ)
    {t : A →+* K} (x : Fiber X t) (y : Fiber Y t) :
    Function.Bijective (pullD i (y.map x f))
  eqn {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K}
    (x : Fiber X t) (y : Fiber Y t) (j : n) :
    pullD i (y.map x f) (r.d s x j) = y.evalN i (η j)

namespace Build

variable {f : Y ⟶ X} {η : n → Y.HN i} (h : Build f η)

lemma computes (h : Build f η) (s : K →+* ℂ)
    {t : A →+* K} (x : Fiber X t) (y : Fiber Y t) :
    Function.Bijective (pullD i (y.map x f)) := by
  obtain ⟨x',y',e,_⟩ := h s t
  exact computes_of x' x y' y f e

lemma frames (h : Build f η) (s : K →+* ℂ) {t : A →+* K} (y : Fiber Y t) :
    FramesAt η y := by

  obtain ⟨_,y',_,e⟩ := h s t
  exact e.of y

def basis (s : K →+* ℂ)
    {t : A →+* K} (x : Fiber X t) : Basis n K (x.cell.HD i) :=
  let y := std Y t
  (h.frames s y).choose.map (LinearEquiv.ofBijective _ (h.computes s x y)).symm

lemma eval (s : K →+* ℂ)
    {t : A →+* K} (x : Fiber X t) (y : Fiber Y t) (j : n) :
    pullD i (y.map x f) (h.basis s x j) = y.evalN i (η j) := by
  let y' := std Y t
  have e : pullD i (y'.map x f) (h.basis s x j) = y'.evalN i (η j) := by
    rw [basis, Basis.map_apply]
    exact ((LinearEquiv.ofBijective _ (h.computes s x y')).apply_symm_apply _).trans
      ((h.frames s y').choose_spec _)
  have : y.map x f = y.map y' (𝟙 _) ≫ y'.map x f := by rw [← map_comp, Category.id_comp]
  rw [this, pullD_comp_apply, e, pullD_map_evalN, pullN_id]

def dframe : DFrame X i n where
  d s _ x := h.basis s x
  lifted := ⟨⟨Y,f, h.computes⟩, η, h.eval⟩

lemma shows : h.dframe.Shows f η := ⟨h.computes, h.eval⟩

end Build

/-! ## Relative logarithmic criterion

Base change square as in `Geo.Hyper.BC.Proof`; here over rings.
-/

namespace LogRecipe
open Geo Opposite

attribute [local irreducible] DiffSpace.derived

attribute [local implicit_reducible] SnPair.openF SnPair.baseChangeFunctor SFT.baseChangeFunctor

local notation "opn" R:max => SnPair.openF (Sp R)
local notation "bch" σ:max => SnPair.baseChangeFunctor (Sp.map σ)

variable (W : Cell (SNC A))

abbrev inside : Cell (SchFT A) := W.map (opn A)
abbrev restrict : W.coh (Log A) ⟶ₖ (inside W).coh (N A) :=
  W.cohAlong (opn A) (LogOpen A)

variable (t : A →+* B)

abbrev outer : Cell (SNC B) := W.map (bch t)

abbrev base : W.coh (Log A) ⟶ₖ (outer W t).coh (Log B) :=
  W.cohAlong (bch t) (LogBase t)

def insideIso : inside (outer W t) ≅ (inside W).bch (Sp.map t) :=
  (W.mapCompIso (bch t) (opn B)).symm ≪≫
  W.mapCompIso (opn A) (SFT.baseChangeFunctor (Sp.map t))

abbrev fiber : Fiber (inside W) t where
  cell := inside (outer W t)
  π := ⟨(insideIso W t).hom⟩
  cart := inferInstanceAs (IsIso (insideIso W t).hom)

open ZArrow FreeAbelianGroup in
lemma spot (i) :
    (fiber W t).π.hom.Spot i i (of (𝟙 _)) :=
  ((W.mapCompIso_inv_spot (bch t) (opn B) i).comp
    (W.mapCompIso_hom_spot (opn A) (SFT.baseChangeFunctor (Sp.map t)) i)).congr
      (comp_id _)

lemma square :
    ((fiber W t).π.pull (Nbase t)).comp (restrict W) =
      (restrict (outer W t)).comp (base W t) := by
  ext n a i q
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, base, restrict]
  rw [Along.val_pull_row_of _ (spot W t i).toRow, val_cohAlong, val_cohAlong, val_cohAlong,
      op_id]
  erw [CategoryTheory.Functor.map_id]
  exact congrArg (fun f => f.f q (a.val i q))
    (logsOpen_base DiffSpace.derived t (W.X i))

def restrictClass (z : (W.coh (Log A)).H i) : (inside W).HN i :=
  (restrict W).H i z

lemma eval_log (t : A →+* K) (z : (W.coh (Log A)).H i) :
    (fiber W t).evalN i (restrictClass W z) =
      (outer W t).fromLog i ((base W t).H i z) := by
  rw [fromLog_eq]
  exact congrArg _ (Cx.square_H_apply (square W t) z)

end LogRecipe

/-! ## Algebraicity -/

namespace DFrame

/-- Ordinary algebraic frame via smooth cohomological resolution:
compute with a cell of smooth schemes; in its cohomology the frame
is given by classes in relative algebraic de Rham hypercohomology. -/
def Ordinary (r : DFrame X i n) : Prop :=
  ∃ (Y : Cell (SchFT A)),
    (∀ v, Smooth (Y.X v).π) ∧
    ∃ (f : Y ⟶ X) (η : n → Y.HN i), r.Shows f η

open Matrix

/-- Transition matrix (columns: second basis in first coordinates)
given by regular functions. -/
def Regular [DecidableEq n] [Fintype n] (r : DFrame X i n) (q : DFrame X i n) : Prop :=
  ∃ Z : GL n A,
    ∀ {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K}
      (x : Fiber X t) (j : n) (l : n),
        (r.d s x).repr (q.d s x l) j = t (Z j l)

end DFrame

/-- All allowed frames are ordinary algebraic after algebraic
stratification, as are all transition matrices, simultaneously
for finitely many requests. (For just one marking, take r=q.) -/
def Algebraicity : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    {ι : Type} [Finite ι] {n : ι → Type}
    [∀ j, DecidableEq (n j)] [∀ j, Fintype (n j)]
    {X : ι → Cell (SchFT A)} {i : ι → ℤ}
    (r q : ∀ j, DFrame (X j) (i j) (n j)),
    ∃ s : Stratification A, ∀ c ∈ s.parts, ∀ j,
      let x := std (X j) c.incl
      ((r j).restrict x).Ordinary ∧
        ((r j).restrict x).Regular ((q j).restrict x)

/-! ## Marked coordinate changes -/

section

open Groups Matrix

variable [DecidableEq n] [Fintype n]

lemma MarkChange.betti_rat (m : MarkChange A n) (s : A →+* ℂ) :
    IsRationalPoint ℚ (m.betti s) := by
  refine isRationalPoint_gl_iff_range.mpr
    ⟨GeneralLinearGroup.map (algebraMap ℤ ℚ) (m.b (Sp.pt s)), ?_⟩
  change GeneralLinearGroup.map ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))
    (m.b (Sp.pt s)) = _
  rw [← IsScalarTower.algebraMap_eq]
  rfl

variable {k : IntermediateField ℚ ℂ}

lemma MarkChange.derham_rat (m : MarkChange A n) (t : A →+* k) :
    IsRationalPoint k (m.derham ((algebraMap k ℂ).comp t)) :=
  isRationalPoint_gl_iff_range.mpr ⟨GeneralLinearGroup.map t m.d, rfl⟩

lemma Template.remark (T : Template A n) (m : MarkChange A n) (t : A →+* k) :
    let Y := T.eval t
    let Z := (T.mark m).eval t
    let s := (algebraMap k ℂ).comp t
    Y.IsHom Z (m.betti s).val ∧
      Y.dR Z (m.betti s).val = (m.derham s).val := by
  rw [Template.eval]
  exact ⟨RSys.isHom_changeFrames (m.betti_rat _) (m.derham_rat _), RSys.dR_changeFrames ..⟩

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
