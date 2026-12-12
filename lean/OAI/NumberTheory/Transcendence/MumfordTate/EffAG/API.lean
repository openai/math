module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.DiagramAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.LineAPI
public import OAI.NumberTheory.Transcendence.Eff.NumberFieldDefs
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Bridge from finite algebraic presentations -/

namespace AGAtlas

variable {R : Type} [CommRing R] [ERep R] {X Y : SchFT R}

/-- Give the graphs between charts by equations.
For identity maps, these are the overlaps.

Equations are to include any chart conditions. It suffices to work
on points with values in local rings.
-/
def graphEquations (a : AGAtlas X) (b : AGAtlas Y) (f : X ⟶ Y) : ETask :=
  INPUT i j, FIND E, PP.Codes (PP.equations E) (a.onCharts b f i j)

/-- Give the scheme by equations for charts and overlaps. -/
def equations (a : AGAtlas X) : ETask :=
  getE a.n ∧ₑ getE (fun i => (a.chart i).P) ∧ₑ a.graphEquations a (𝟙 _)

end AGAtlas

class AtlasBridge : Prop where
  fromEquations : Can (ERING R, ALL (X : SchFT R) (a : AGAtlas X),
    letI := a.frame
    a.equations ⟶ₑ (schemeData X ∧ₑ getE a))
  fromGraphEquations : Can (ERING R,
    ALL (X Y : SchFT R) (a : AGAtlas X) (b : AGAtlas Y) (f : X ⟶ Y),
      letI := a.frame
      letI := b.frame
      a.equations ⟶ₑ b.equations ⟶ₑ a.graphEquations b f ⟶ₑ getE f)
  toEquations : Can (ERING R, ESCH R X, INPUT a : AGAtlas X, a.equations)
  toGraphEquations : Can (ERING R, ESCH R X Y,
    INPUT (a : AGAtlas X) (b : AGAtlas Y) (f : X ⟶ Y), a.graphEquations b f)

/-! ## Summary -/

class AG : Prop where
  basic : AGBasic
  full : FullMapAPI
  sub : SubAPI
  reg : RegAPI
  point : PointAPI
  eqns : EqnsAPI
  view : ViewAPI
  affine : AffineAPI
  geom : GeomAPI
  line : LineAPI
  bridge : AtlasBridge

attribute [instance] AG.basic AG.full AG.sub AG.reg AG.point
  AG.eqns AG.view AG.affine AG.geom AG.line AG.bridge

class NFViewAPI : Prop where
  view : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
    nfData K ⟶ₑ FIND _v : RingView (algebraMap ℚ K), True)

lemma AG.assemblyStep :
    AGBasic → FullMapAPI → SubAPI → RegAPI → PointAPI →
      EqnsAPI → ViewAPI → AffineAPI → GeomAPI → LineAPI → AtlasBridge → AG :=
  AG.mk

/-! ## Existence of inputs -/

lemma eff_of_enumerate {α : Sort*} [ERep α] (h : Can (enumerate α)) (x : α) : Eff x := by
  obtain ⟨_, _, hp, _, hf⟩ := h
  obtain ⟨n, ha⟩ := hp x
  exact ⟨_, hf n (natArg n) (natArg_out n) x ha⟩

namespace AG

variable [AG] {R : Type} [CommRing R] [IsNoetherianRing R] [ERep R]
variable (hR : Can (enumRing R))
include hR

lemma eff_schemeData (X : SchFT R) [AGFrame X] : Can (schemeData X) :=
  eff_of_enumerate (by eff) (display X)

variable {X Y : SchFT R} [AGFrame X] [AGFrame Y]

lemma eff_hom (f : X ⟶ Y) : Eff f := by
  have := eff_schemeData hR X
  have := eff_schemeData hR Y
  apply eff_of_enumerate
  eff

lemma eff_atlas (a : AGAtlas X) : Eff a := by
  have := eff_schemeData hR X
  apply eff_of_enumerate
  eff

omit [AGFrame X] in
lemma eff_equations (a : AGAtlas X) : Can a.equations := by
  let := a.frame
  have := eff_schemeData hR X
  have := eff_atlas hR a
  eff_apply AtlasBridge.toEquations R X a <;> eff

omit [AGFrame X] [AGFrame Y] in
lemma eff_graphEquations (a : AGAtlas X) (b : AGAtlas Y) (f : X ⟶ Y) :
    Can (a.graphEquations b f) := by
  let := a.frame
  let := b.frame
  have := eff_schemeData hR X
  have := eff_schemeData hR Y
  have := eff_atlas hR a
  have := eff_atlas hR b
  have := eff_hom hR f
  eff_apply AtlasBridge.toGraphEquations R X Y a b f <;> eff

end AG

end OAI.NumberTheory.Transcendence.Effective
