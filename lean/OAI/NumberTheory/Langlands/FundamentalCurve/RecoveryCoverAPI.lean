module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Field
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Game
public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Covering torsors and inertia: targets in FC:main:cover
Full level. Also the two simple-connectivity theorems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites _root_.CategoryTheory

section
variable {k : Type} [CommRing k]

/-- Geometric point. -/
def Sites.Geometric (S : Aff k) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K),
    S = Opposite.op (CommAlgCat.of k K)

/-- On the closed locus V indexed by x (on fields). -/
def Marks.OnPoint {D : Display k} {X : Type} [TopologicalSpace X]
    (M : Marks X D) (x : X) (U : D.Test) : Prop :=
  (M.m {x}).on U = ⊥

variable {G : Ground} (F : Frame k G.Z)

/-- FC:over:inertia, for every action coming from an abstract group.
In particular for each field subgroup, using its inclusion. Inertia group
at geometric test = arrows over the ambient identity (identified with a
subgroup by the multiplicative tag, explicitly injective; all such arrows are
automatically isomorphisms).

`Equation`: tag h occurs iff its image in Z is trivial or fixes a point x
carrying the test; for embeddings this is the stabilizer, trivial off all V's.
-/
structure Sites.Frame.Inertias (M : Marks G.Pt (F.pow 1)) : Prop where
  all_points (x) : ∃ X, Geometric X.base ∧ M.OnPoint x X
  disjoint {x y X} : Geometric X.base → M.OnPoint x X → M.OnPoint y X → x = y
  equation {H : Type} [Group H] (ψ : H →* G.Z)
      (X : (F.unaryDeck ψ).quot.Test) (hx : Geometric X.base) (h : H) :
    (∃ f : X ⟶ X, (F.unaryAct ψ).proj.map f = 𝟙 _ ∧ (F.unaryDeck ψ).tag f = h) ↔
      ψ h = 1 ∨ ∃ x, M.OnPoint x ((F.unaryDeck ψ).up X) ∧ ψ h • x = x
  injective {H : Type} [Group H] (ψ : H →* G.Z)
      (X : (F.unaryDeck ψ).quot.Test) (f g : X ⟶ X) :
    (F.unaryAct ψ).proj.map f = (F.unaryAct ψ).proj.map g →
    (F.unaryDeck ψ).tag f = (F.unaryDeck ψ).tag g → f = g

end

namespace Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
  [SecondCountableTopology T.K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

local notation "L" => (Level.full : T.Level)

/-- Common frame (full level). -/
abbrev commonCurve := (L).game.curve true
/-- Site of the common curve in the ambient topos. -/
abbrev commonSite := T.commonCurve.pow 1
/-- Markings on it, in particular the V's. -/
abbrev commonLines := (L).game.line true (L).score true

abbrev zfCover := T.commonCurve.unaryDeck (ZF.subtype T.K ι).toMonoidHom

abbrev kfCover := T.commonCurve.partialCover (ZF.subtype T.K ι).toMonoidHom

/-- Field flow quotient stack. -/
abbrev zfCurve := (T.zfCover ι).quot

/-- Field curve. -/
abbrev kfCurve := (T.kfCover ι).quot

/-- FC:main:cover discrete covering, quotient and inertia assertions. -/
structure CoverClauses : Prop where
  universal {E : Type} [Field E] [NumberField E] (i : ClosureHom ℚ E) :
    (T.zfCover i).UniversalDiscrete
  flow {E : Type} [Field E] [NumberField E] (i : ClosureHom ℚ E) :
    T.commonCurve.Running (ZF.subtype T.K i).toMonoidHom
  inertia : T.commonCurve.Inertias T.commonLines

/-- FC:rec:simple at full level. -/
def UnarySimple : Prop :=
  SimpleSite ((L).game.stack (Context.free _ 1))

/-- FC:over:simple. -/
def OverSimple : Prop :=
  SimpleSite T.commonSite

end Tower

def HaveUnarySimple : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] [SecondCountableTopology T.K], T.UnarySimple

def HaveOverSimple : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] [SecondCountableTopology T.K], T.OverSimple

def HaveCoverClauses : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] [SecondCountableTopology T.K], T.CoverClauses

end OAI.NumberTheory.Langlands.FundamentalCurve
