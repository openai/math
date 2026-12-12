module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCochain
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-! # More effective operations: wrappers, pullback Along

Wrappers at points: Unit, Single, Pair, Shift, connecting map.
Evaluation of H⁰; also pullback in cells along base change.

For the basic cochain operations (and continuous maps),
see `BettiCochain`; for complex points and probes, and the
Betti computation specs, see `BettiScheme`.

Typically use with `[AnSA] [CellAPI] [AG] [BettiCompute]`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff

open Betti

local instance repShiftIndices {C : Type*} [Category* C] (X : Cell C)
    [ERep X.ι] (s : ℤ) : ERep (X.shift s).ι :=
  inferInstanceAs (ERep X.ι)

local instance repShiftSpaces {C : Type*} [Category* C] (F : C ⥤ TopCat.{0})
    (X : Cell C) [∀ i, SACode (F.obj (X.X i))] (s : ℤ) :
    ∀ i, SACode (F.obj ((X.shift s).X i)) :=
  fun i => inferInstanceAs (SACode (F.obj (X.X i)))

local instance repSingleIndices {C : Type*} [Category* C] (X : C) :
    ERep (Cell.single X).ι :=
  inferInstanceAs (ERep Unit)

local instance repSingleSpaces {C : Type*} [Category* C] (F : C ⥤ TopCat.{0})
    (X : C) [SACode (F.obj X)] :
    ∀ i, SACode (F.obj ((Cell.single X).X i)) :=
  fun _ => inferInstanceAs (SACode (F.obj X))

@[effect] lemma shiftS :
    Can (BDiag C F, BCell C F X, BRing R, INPUT s i j : ℤ,
      ALL h : s+j=i, getE (X.shiftS F R h)) := by
  unfold Cell.shiftS
  eff

@[effect] lemma singleS :
    Can (BDiag C F, ALL (X : C) [SACode (F.obj X)],
      BRing R, addGroupOps R ⟶ₑ INPUT i, getE (Cell.singleS F R i X)) := by
  unfold Cell.singleS
  eff

open Cell in
@[effect] lemma pairS :
    Can (BDiag C F, ALL (X Y : C) (f : Y ⟶ X) [code : ∀ k, SACode (F.obj ((pair f).X k))],
      letI : SACode (F.obj X) := code (.inr ())
      letI : SACode (F.obj Y) := code (.inl ())
      BRing R, addGroupOps R ⟶ₑ INPUT i, getE (Cell.pairS F R i f)) := by
  eff_intro C _ F X Y f code
  let : SACode (F.obj X) := code (.inr ())
  let : SACode (F.obj Y) := code (.inl ())
  unfold Cell.pairS
  eff (full)

open Cell Cx in
@[effect] lemma deltaS :
    Can (BDiag C F, ALL (X Y : Cell C) [ERep X.ι] [ERep Y.ι] (f : X ⟶ Y)
          [code : ∀ k, SACode (F.obj ((cone f).X k))],
      letI : ∀ i, SACode (F.obj (X.X i)) := fun i => code (.inl i)
      BRing R, addGroupOps R ⟶ₑ INPUT i j : ℤ, ALL h : i + 1 = j,
        getE (Cell.δS F R f h)) := by
  eff_intro C _ F X Y _ _ f code
  let : ∀ i, SACode (F.obj (X.X i)) := fun i => code (.inl i)
  let : ∀ i, SACode (F.obj (Y.X i)) := fun i => code (.inr i)
  eff_intro' R i j h x
  let P := via F R
  eff_via (isoHEquiv (cohConeIso P f) j).symm (fiber.δ (Cell.pull P f) h x)
  · unfold P fiber.δ
    eff
  · exact (isoHEquiv (cohConeIso P f) j).symm_apply_eq.mpr
      (cohConeIso_coneδ P f h x).symm

-- Shortcut avoids a projection tower
-- (... unop (op ((cone f).X i))) in instance search.
instance (priority := low) repViaTerm {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) (X : C)
    [SACode (F.obj X)] (B : Type) [AddCommGroup B] [ERep B] (i : ℤ) :
    ERep (((via F B).obj (Opposite.op X)).E i) :=
  inferInstance

/-! ## Wrappers at points -/

scoped macro "BAt " R:ident ppSpace s:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R] ($s:ident : (Sp $R).pt ℂ), $t)

example :
    Can (BAt R s, ALL (X Y : Cell (SchFT R)) [CellRep X] [CellRep Y] (f : X ⟶ Y),
      BRing A, addGroupOps A ⟶ₑ INPUT i j : ℤ,
        (ALL h : i + 1 = j, getE (Cell.δB s A f h)) ∧ₑ
        (INPUT d, ALL h : d+j=i, getE (X.shiftB s A h))) := by eff

@[effect] lemma singleB :
    Can (BAt R s, ALL (X : SchFT R) [AGFrame X],
      BRing A, addGroupOps A ⟶ₑ INPUT i, getE (Cell.singleB s A i X)) := by
  eff_intro' R s X A i
  eff_change getE (Cell.singleS (SFT.anFunctor s) A i X)
  eff

@[effect] lemma pairB :
    Can (BAt R s, ALL (X Y : SchFT R) [AGFrame X] [AGFrame Y] (f : Y ⟶ X),
      BRing A, addGroupOps A ⟶ₑ INPUT i,
        getE (Cell.pairB s A i f)) := by
  eff_intro' R s X Y f A i
  eff_change getE (Cell.pairS (SFT.anFunctor s) A i f)
  eff

example [AnSA] [FullMapAPI] [CellAPI] :
    Can (ERING R, ALL s : (Sp R).pt ℂ, ECELL R X Y, BRing A, addGroupOps A ⟶ₑ INPUT i,
      (INPUT f : X ⟶ Y, getE (Cell.pullB s A i f)) ∧ₑ
      (INPUT e : X ≅ Y, getE (Cell.pullBIso s A i e))) := by eff

/-! ## H⁰ -/

section
variable [ESABase]

@[effect] lemma point_eff :
    Can (BSpace X, ALL x : X, esaC x ⟶ₑ getE (point x)) := by
  unfold point
  eff

@[effect] lemma evalZero_eff :
    Can (BSpace X, BCoef A, ALL x : X, esaC x ⟶ₑ
      INPUT c : (cochain A X).E 0, getE (evalZero c x)) := by
  eff_intro' X A x c
  rw [evalZero_apply]
  eff

@[effect] lemma value_eff :
    Can (BSpace X, BCoef A, ALL x : X, esaC x ⟶ₑ getE (value (A := A) x)) := by
  eff_intro' X A x (a,ha)
  eff_obtain c hc := ha
  rw [← hc.2, value_cl _ hc.1]
  eff

end

@[effect] lemma constEquiv_eff [ESATheory] :
    Can (ESPACE X, BCoef A, ALL [PathConnectedSpace X] (R : Type) [Ring R] [Module R A],
      getE (constEquiv X A R)) := by
  eff_intro' X A R
  eff_split
  · eff_change getE (constClass (A := A) X)
    eff
  · eff_obtain x _ := esa.point X (fun _ => True) ⟨Classical.arbitrary X,trivial⟩
    · eff
    · esa_eff
    eff_intro a
    eff_via value x a
    · eff
    · exact ((constEquiv X A R).symm_apply_eq.mpr (constClass_value x a).symm).symm

@[effect] lemma unitB [AnSA] [SchAPI] :
    Can (ERING R, EBASE R s, BRing A, addGroupOps A ⟶ₑ getE (Cell.unitB s A)) := by
  unfold Cell.unitB
  eff

/-! ## Along a base change

A morphism of cells Along base change gives effective pullback if its
realization (as a morphism after base change in target) is
semialgebraic and the comparison transformation on vertices is
semialgebraic. Instance: the pullback on HB at compatible base points.
-/

section

open AlgebraicGeometry.SFT (baseChangeFunctor)

attribute [local implicit_reducible] SFT.baseChangeFunctor

@[effect] lemma alongS [ESABase] [FreeAbAPI] :
    Can (ALL (S T : Scheme) (u : S ⟶ T)
        (F : SFT S ⥤ TopCat.{0}) (G : SFT T ⥤ TopCat.{0}),
      BCell (SFT S) F X, BCell (SFT T) G Y,
      ALL [∀ i, SACode (F.obj ((Y.bch u).X i))]
          (f : X.Along Y u) (τ : baseChangeFunctor u ⋙ F ⟶ G),
      cellSAMap F f.hom ⟶ₑ finData Y.ι ⟶ₑ
      (INPUT i, getE (show F.obj ((Y.bch u).X i) ⟶ _ from τ.app (Y.X i))) ⟶ₑ
      BRing A, addGroupOps A ⟶ₑ INPUT j, getE (f.pullS A j τ)) := by
  eff_intro' S T u F G X Y f τ A j
  eff_have : finData (Y.bch u).ι
  · eff_change finData Y.ι
    eff
  eff_change getE ((f.pull (P := via F A) (viaPull A τ)).H j)
  unfold Cell.Along.pull
  eff

variable [AnSA] [FullMapAPI] [CellAPI]

omit [CellAPI] in
@[effect] lemma cart_an :
    Can (ERING R S, ESCH R X, ESCH S Y, INPUT (u : Sp R ⟶ Sp S) (a : SFT.Cart u X Y),
      ALL (s : (Sp R).pt ℂ) (t : (Sp S).pt ℂ) (h : u.pt s = t), getE (a.an h)) := by
  eff_intro' R S X Y u a s t h
  subst t
  eff_change esa (a.pt : X.pt s → Y.pt (u.pt s))
  eff

@[effect] lemma an_bc :
    Can (ERING R S, ESCH S Y, INPUT u : Sp R ⟶ Sp S,
      ALL (s : (Sp R).pt ℂ) (t : (Sp S).pt ℂ) (h : u.pt s = t),
        getE (show (SFT.anFunctor s).obj (Y.baseChange u) ⟶ _ from (SFT.anBC u h).app Y)) := by
  eff_intro' R S Y u s t h
  eff_change getE ((Y.cart u).an h)
  eff

@[effect] lemma alongB :
    Can (ERING R S, ECELL R X, ECELL S Y, INPUT (u : Sp R ⟶ Sp S) (f : X.Along Y u),
      ALL (s : (Sp R).pt ℂ) (t : (Sp S).pt ℂ) (h : u.pt s = t),
      BRing A, addGroupOps A ⟶ₑ INPUT j, getE (f.pullB A j h)) := by
  unfold Cell.Along.pullB
  eff

/-- Inverse by search. Use e.g. for ℤ, ℚ, finite coefficients. -/
@[effect] lemma alongB_equiv :
    Can (ERING R S, ECELL R X, ECELL S Y, INPUT (u : Sp R ⟶ Sp S) (f : X.Along Y u),
      ALL (s : (Sp R).pt ℂ) (t : (Sp S).pt ℂ) (h : u.pt s = t) (hf : f.IsCart),
      BRing A, addGroupOps A ⟶ₑ INPUT j,
      enumerate (Y.HB t A j) ⟶ₑ semiEqE (X.HB s A j) ⟶ₑ getE (hf.pullBEquiv A j h)) := by
  unfold Cell.Along.IsCart.pullBEquiv
  eff

example [BettiCompute] :
    Can (ERING R S, ECELL R X, ECELL S Y, INPUT (u : Sp R ⟶ Sp S) (f : X.Along Y u),
      EBASE R s, EBASE S t, ALL (h : u.pt s = t) (hf : f.IsCart),
        INPUT j, getE (hf.pullBEquiv ℤ j h)) := by eff

end

end OAI.NumberTheory.Transcendence.Effective.BettiEff
