module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotCat
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Complex points as plot spaces

Functors on schemes, and compatibility with base change maps and
the functors to topological spaces.
-/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {S T : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ}

namespace Scheme.Hom

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {π : X ⟶ S} {ρ : Y ⟶ T} (u : S ⟶ T)

/-- Complex-points plot space. -/
abbrev anPlot (π : X ⟶ S) (s : S.pt ℂ) : PlotCat .hol := .of .hol (π.An s)

def anSqPlot (w : f ≫ ρ = π ≫ u) (h : u.pt s = t) :
    π.anPlot s ⟶ ρ.anPlot t :=
  ⟨_, f.regAt_anSq u w h⟩

lemma anSqPlot_apply (w : f ≫ ρ = π ≫ u) (h : u.pt s = t) (x) :
    f.anSqPlot u w h x = f.anSq u w h x := rfl

lemma anSqPlot_isIso (sq : IsPullback f π ρ u) (h : u.pt s = t) :
    IsIso (f.anSqPlot u sq.w h) :=
  ⟨⟨⟨_, sq.regAt_anHomeomorph_symm h⟩,
    PlotCat.hom_ext (sq.anHomeomorph h).symm_apply_apply,
    PlotCat.hom_ext (sq.anHomeomorph h).apply_symm_apply⟩⟩

end Scheme.Hom

namespace SFT

@[implicit_reducible]
def anPlotFunctor (s : S.pt ℂ) : SFT S ⥤ PlotCat .hol where
  obj X := X.π.anPlot s
  map f := ⟨f.pt, f.hom.regAt_an f.over⟩
  map_id _ := PlotCat.hom_ext pt_id
  map_comp f g := PlotCat.hom_ext (pt_comp f g)

lemma anPlotFunctor_obj (s : S.pt ℂ) (X : SFT S) :
    (anPlotFunctor s).obj X = PlotCat.of .hol (X.pt s) := rfl

lemma anPlotFunctor_map (s : S.pt ℂ) {X Y : SFT S} (f : X ⟶ Y) (x : X.pt s) :
    (anPlotFunctor s).map f x = f.pt x := rfl

lemma anPlotFunctor_map_eq (s : S.pt ℂ) {X Y : SFT S} (f : X ⟶ Y) :
    (anPlotFunctor s).map f =
      f.hom.anSqPlot (𝟙 S) (by simp) (Scheme.pt.pt_id s) := rfl

lemma anPlotFunctor_forget (s : S.pt ℂ) :
    anPlotFunctor s ⋙ PlotCat.forgetTop _ = anFunctor s := rfl

variable (u : S ⟶ T)

def anPlotBC (h : u.pt s = t) :
    (baseChangeFunctor u ⋙ anPlotFunctor s) ⟶ anPlotFunctor t where
  app X := (X.cart u).hom.anSqPlot u (X.cart u).over h
  naturality _ _ f := (PlotCat.forgetTop _).map_injective ((anBC u h).naturality f)

lemma anPlotBC_app (h : u.pt s = t) (X : SFT T) :
    (anPlotBC u h).app X = (X.cart u).hom.anSqPlot u (X.cart u).over h := rfl

lemma anPlotBC_forget (h : u.pt s = t) :
    Functor.whiskerRight (anPlotBC u h) (PlotCat.forgetTop _) = anBC u h := rfl

instance (h : u.pt s = t) (X : SFT T) : IsIso ((anPlotBC u h).app X) :=
  Scheme.Hom.anSqPlot_isIso _ _ (X.cart u).pb _

instance (h : u.pt s = t) : IsIso (anPlotBC u h) :=
  NatIso.isIso_of_isIso_app _

lemma anPlotBC_comp {U : Scheme.{0}} (v : T ⟶ U) (w : S ⟶ U) (e : u ≫ v = w)
    {q : U.pt ℂ} (hu : u.pt s = t) (hv : v.pt t = q) (hw : w.pt s = q)
    (X : SFT U) :
    (anPlotBC u hu).app (X.baseChange v) ≫ (anPlotBC v hv).app X =
      (anPlotFunctor s).map (X.baseChangeCompIso u v w e).hom ≫
        (anPlotBC w hw).app X := by
  refine PlotCat.hom_ext fun x => Subtype.ext ?_
  change (X.cart v).hom.pt (((X.baseChange v).cart u).hom.pt x.1) =
    (X.cart w).hom.pt ((X.baseChangeCompIso u v w e).hom.hom.pt x.1)
  exact congrArg
    (fun g : ((X.baseChange v).baseChange u).X ⟶ X.X => g.pt x.1)
    (baseChangeCompIso_hom u v w e).symm

lemma anPlotBC_id (u : S ⟶ S) (e : 𝟙 S = u) (h : u.pt s = s) (X : SFT S) :
    (anPlotBC u h).app X =
      (anPlotFunctor s).map ((X.cart u).iso ((Cart.id X).cast e)).hom := by
  subst u
  refine PlotCat.hom_ext fun x => Subtype.ext ?_
  change (X.cart (𝟙 _)).hom.pt x.1 = X.baseChangeIdIso.hom.hom.pt x.1
  simp

end SFT
end AlgebraicGeometry
