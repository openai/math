module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Calibers
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Reflect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.GammaDense
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global

/-! Compare the unary square lift criterion on a dense span. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k] {D : Display k}
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P] {U : Setup D P}

lemma tmap_square {R S : CommAlgCat.{0} k} {f : R ⟶ S}
    {d : Deco R} {d' : Deco S} (h : d.Hom d' f) {x x'} (hx : h.omap x = x') :
    h.tmap (d.tsq fun _ => Square.sq ℝ x) = d'.tsq fun _ => Square.sq ℝ x' := by
  simp only [h.tmap_tsq, Square.map_sq, LinearMap.restrictScalars_apply, hx]

variable [HaveOmega k] [IsSite D] [U.Good] {C : Display k} [IsSite C]

lemma SquareLifts.pull {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
    {V : Setup C Q} [V.Good] {F : DisplayMap C D} {φ : P →ₗ[ℝ] Q}
    (h : U.Compare V F φ) {x p} (hx : U.SquareLifts x p) :
    V.SquareLifts (h.mapping.gpull x) (φ p) := by
  obtain ⟨y,hy⟩ := hx
  refine ⟨h.d.sections y, fun X => ?_⟩
  erw [← tmap_square (h.mapping X) (h.mapping.gpull_app x X).symm]
  exact h.cmp.lifted (Y := X) (hy (F.obj X))

variable (F : DisplayMap C D) [IsDense F]

omit [IsSite C] [IsSite D] [HaveOmega k] [U.Good] in
private lemma dense (x : Γₘ U.family.O) (p : P) (y : Γₘ U.ds)
    (h : ∀ X, U.ext.Lifted
      ((U.dec (F.obj X)).tsq fun _ => Square.sq ℝ (x.app (F.obj X))) p
      (y.app (F.obj X))) :
    U.SquareLifts x p := by
  refine ⟨y, fun X => .locality ((F.hit X).mono ?_)⟩
  rintro Z _ ⟨W,g,f,rfl⟩
  rw [resm_comp_apply, resm_comp_apply]
  apply Extension.Lifted.res
  have ht : resm U.ext.T f ((U.dec X).tsq fun _ => Square.sq ℝ (x.app X)) =
      (U.dec (F.obj W)).tsq fun _ => Square.sq ℝ (x.app (F.obj W)) :=
    tmap_square (U.family.hom f) (x.natural f)
  have hd : resm U.ext.D f (y.app X) = y.app (F.obj W) := y.natural f
  rw [ht, hd]
  exact h W

lemma of_squareLifts_restrict {x p}
    (h : (U.restrict F).SquareLifts ((U.family.mapping_restrict F).gpull x) p) :
    U.SquareLifts x p := by
  obtain ⟨y',hy'⟩ := h
  let z : Γₘ (F.functor.op ⋙ U.ds) := .mk y'.app (by
    intro X Y f
    change resm U.ds (F.map f) (y'.app Y) = _
    erw [← resm_restrict (Deco.dSheaf k) U.family F f]
    exact y'.natural f)
  obtain ⟨y,ey⟩ := (Γₘ.res_bijective F U.ds_sheaf).surjective z
  refine dense F x p y fun X => ?_
  have ed : y.app (F.obj X) = y'.app X := congrArg (·.app X) ey
  have et : ((U.family.mapping_restrict F).gpull x).app X = x.app (F.obj X) :=
    Deco.omap_id (U.dec (F.obj X)) _
  rw [ed, ← et]
  exact reflect_lifted (U.ord.reflects_dense F) (hy' X)

variable {E : Display k} {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
  [IsSite E] {V : Setup E Q} [V.Good] (G : DisplayMap C E) [IsDense G]

omit [IsDense F] in
lemma caliper_of {φ : P →ₗ[ℝ] Q}
    (eq : U.family.restrict F = V.family.restrict G)
    (a : (U.ord.restrict F).Comparable (V.ord.restrict G) (.id C) φ) :
    U.Caliper V F G φ where
  eq := eq
  square h {u v p} e hu := by
    apply of_squareLifts_restrict G
    have c : (U.restrict F).Compare (V.restrict G) (.id C) φ := by
      refine ⟨?_,a⟩
      change (U.family.restrict F).Mapping (V.family.restrict G) (.id C)
      rw [eq]
      exact fun _ => Deco.hom_id _
    have k : (U.restrict F).SquareLifts (h.gpull v) p := by
      rw [← e]
      exact hu.pull (U.compare_restrict F)
    have k' := k.pull c
    erw [h.gpull_comp c.mapping v] at k'
    exact k'

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
