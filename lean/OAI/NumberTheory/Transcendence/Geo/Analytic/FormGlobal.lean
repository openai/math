module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFunctor
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDiagram
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
public import OAI.NumberTheory.Transcendence.Geo.Cx.Shift

/-! # Comparing smooth forms with global sections

`Form.toGlobal X` sends smooth forms to global sections, identified
via their germs; this is an isomorphism of complexes with inverse
`Form.ofGlobal X`. Natural transformations on `PlotCat`:
`formsToGlobal`, `formsOfGlobal`.

We import the general DiagramRG API for its global-sections functor
and the TopSite API for global evaluation, but do not yet discuss
higher cohomology.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y] {i : ℤ}

def topGerm (x : X) : cx X ⟶ₖ (sh X).cx.stalk x :=
  (germHom (show x ∈ (⊤ : Opens X) from trivial)).cx

theorem topGerm_linear (x : X) : (topGerm x).Linear ℂ :=
  germHom_linear _

theorem global_topGerm (a : (cx X).E i) :
    ((sh X).cx.sheets i).Global (fun x => (topGerm x).f i a) :=
  fun U => global_germHom a.val U

@[simp] theorem topGerm_val (a : (cx X).E i) (x : X) :
    ((topGerm x).f i a).val = (val a).raw x :=
  (raw_top ..).symm

variable (X) in
/-- From global forms to global sections of the sheaf complex. -/
def toGlobal : cx X ⟶ₖ (sh X).cx.globalCx :=
  CxSh.toSection _ _ (fun x _ => topGerm x)
    (fun _ a U _ _ => global_topGerm a U)

@[simp] theorem gEval_toGlobal (x : X) :
    ((sh X).cx.gEval x).comp (toGlobal X) = topGerm x := rfl

@[simp] theorem gEval_toGlobal_apply (x : X) (a : (cx X).E i) :
    ((sh X).cx.gEval x).f i ((toGlobal X).f i a) = (topGerm x).f i a := rfl

theorem toGlobal_linear : (toGlobal X).Linear ℂ :=
  fun i c a => CxSh.section_ext (fun x _ => topGerm_linear x i c a)

theorem toGlobal_bijective (i : ℤ) : Function.Bijective ((toGlobal X).f i) := by
  constructor
  · intro a b h
    refine val_injective (raw_injective (funext fun x => ?_))
    rw [← topGerm_val, ← topGerm_val, ← gEval_toGlobal_apply, ← gEval_toGlobal_apply, h]
  · intro s
    let b (x : X) := ((sh X).cx.gEval x).f i s
    have hb : (sh X).sheets.Global (fun x => (b x).val) :=
      fun U => CxSh.global_gEval s U
    obtain ⟨α,e⟩ := global_iff.mp hb
    have ha : α.HasDeg i := hasDeg_of_germ fun x _ => by
      rw [← raw_top, e]
      exact (b x).property
    let a : (cx X).E i := ⟨α,ha⟩
    exact ⟨a, CxSh.section_ext fun x _ => GA.Piece.ext
      ((topGerm_val a x).trans (congrFun e x))⟩

theorem toGlobal_qiso : (toGlobal X).Qiso := (toGlobal X).qiso_of_bijective toGlobal_bijective

variable (X) in
/-- From sheaf global sections to global forms. -/
def ofGlobal : (sh X).cx.globalCx ⟶ₖ cx X :=
  (toGlobal X).inverse toGlobal_bijective

@[simp] theorem ofGlobal_toGlobal_apply (a : (cx X).E i) :
    (ofGlobal X).f i ((toGlobal X).f i a) = a :=
  Cx.Hom.inverse_f_apply ..

@[simp] theorem toGlobal_ofGlobal_apply (s : (sh X).cx.globalCx.E i) :
    (toGlobal X).f i ((ofGlobal X).f i s) = s :=
  Cx.Hom.f_inverse_apply ..

@[simp] theorem ofGlobal_toGlobal : (ofGlobal X).comp (toGlobal X) = .id _ :=
  Cx.Hom.ext (fun _ => ofGlobal_toGlobal_apply)

@[simp] theorem toGlobal_ofGlobal : (toGlobal X).comp (ofGlobal X) = .id _ :=
  Cx.Hom.ext (fun _ => toGlobal_ofGlobal_apply)

theorem ofGlobal_linear : (ofGlobal X).Linear ℂ := by
  intro i c s
  apply (toGlobal_bijective i).injective
  rw [toGlobal_ofGlobal_apply, toGlobal_linear, toGlobal_ofGlobal_apply]

@[simp] theorem topGerm_ofGlobal (x : X) :
    (topGerm x).comp (ofGlobal X) = (sh X).cx.gEval x := by
  rw [← gEval_toGlobal, Cx.Hom.comp_assoc, toGlobal_ofGlobal]
  rfl

/-! ## Naturality -/

theorem toGlobal_square {A : Cx} {f : A ⟶ₖ cx X} {g : A ⟶ₖ (sh X).cx.globalCx} :
    (toGlobal X).comp f = g ↔ f = (ofGlobal X).comp g :=
  ⟨fun h => by rw [← h, ← Cx.Hom.comp_assoc, ofGlobal_toGlobal]; rfl,
   fun h => by rw [h, ← Cx.Hom.comp_assoc, toGlobal_ofGlobal]; rfl⟩

theorem ofGlobal_naturality {f : cx X ⟶ₖ cx Y}
    {g : (sh X).cx.globalCx ⟶ₖ (sh Y).cx.globalCx}
    (h : g.comp (toGlobal X) = (toGlobal Y).comp f) :
    f.comp (ofGlobal X) = (ofGlobal Y).comp g := by
  rw [← toGlobal_square, ← Cx.Hom.comp_assoc, ← h, Cx.Hom.comp_assoc, toGlobal_ofGlobal]
  rfl

theorem toGlobal_pull (f : C(X,Y)) (hf : ∀ x, SmoothAt f x) :
    (shMap f hf).cx.global.comp (toGlobal Y) =
      (toGlobal X).comp (pullCx (V := ⊤) f (fun x _ => hf x) (fun _ _ => trivial)) :=
  Cx.Hom.ext fun _ a => CxSh.section_ext fun x _ => GA.Piece.ext <|
    stalkPull_germ (x := x) (hf := hf x) (e := rfl) (U := ⊤) (V := ⊤)
      trivial trivial (fun y _ => hf y) (fun _ _ => trivial) a.val

theorem toGlobal_bar :
    shBar.cx.global.comp (toGlobal X) = (toGlobal X).comp barCx :=
  Cx.Hom.ext fun _ a => CxSh.section_ext fun x _ => GA.Piece.ext <|
    stalkBar_germ (x := x) (U := ⊤) trivial a.val

end Form

namespace PlotCat

open CategoryTheory Opposite

variable (k : Reg)

def formsToGlobal : Cx.NatX (forms k) (smoothCoeffs k).globalCx where
  app X := Form.toGlobal X.unop
  naturality f :=
    Form.toGlobal_pull f.unop.toContinuousMap fun x => (f.unop.regAt x).smoothAt

theorem formsToGlobal_linear : (formsToGlobal k).Linear ℂ :=
  fun _ => Form.toGlobal_linear

def formsOfGlobal : Cx.NatX (smoothCoeffs k).globalCx (forms k) where
  app X := Form.ofGlobal X.unop
  naturality f := Form.ofGlobal_naturality ((formsToGlobal k).naturality f)

theorem formsOfGlobal_linear : (formsOfGlobal k).Linear ℂ :=
  fun _ => Form.ofGlobal_linear

@[simp] theorem formsToGlobal_ofGlobal :
    (formsToGlobal k).comp (formsOfGlobal k) = .id _ :=
  Cx.NatX.ext fun _ => Form.toGlobal_ofGlobal

@[simp] theorem formsOfGlobal_toGlobal :
    (formsOfGlobal k).comp (formsToGlobal k) = .id _ :=
  Cx.NatX.ext fun _ => Form.ofGlobal_toGlobal

theorem formsToGlobal_bar :
    (smoothBar k).cx.global.comp (formsToGlobal k) =
      (formsToGlobal k).comp (formsBar k) :=
  Cx.NatX.ext fun X => Form.toGlobal_bar (X := X.unop)

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
