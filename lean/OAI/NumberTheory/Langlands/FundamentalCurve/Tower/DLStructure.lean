module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StageGroup
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Successive
public import OAI.NumberTheory.Langlands.WireSys.ModelPresentations
public import OAI.NumberTheory.Langlands.WireSys.Recipe.RecipeUses

/-!
# Products: structure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

/-- Finite expressions with inputs from designated levels. -/
def fragments (L : J → T.Level) : (T.prod J).Sub :=
  Recipe.values T.axis fun j => T.D.sub.incl.comap (L j).D.sub

/-- Properties of systems at a tuple of levels (including full level).
The system `(T.stages L).sys` is the subsystem of the product on
cuts with `(T.stages L).mem`. -/
structure StageStructure (L : J → T.Level) : Prop where
  available (j : J) : (L j).D.sub ≤ T.D.sub
  generated : T.stages L = (fragments L).attain
  attained : (T.stages L).sys.Attained
  reindex {I : Type} [Finite I] (f : I ↪ J) {X} (p : (T.prod I).pred X) :
    (T.stages L).mem (T.reindex f p) ↔ (T.stages (L ∘ f)).mem p
  axis (j : J) {X} (p : T.unary.pred X) :
    (T.stages L).mem (T.axis j p) ↔ (L j).D.sub.mem p.val
  action : (stagesAction L).sub = T.stages L
  continuous : (stagesAction L).IsContinuous
  quotient : (T.stagesFull J).QuotientAction (stagesAction L) (stageProj L)
  transition {M : J → T.Level} (h : M ≤ L) :
    (stagesAction L).QuotientAction (stagesAction M) (stageLE h)
  input (z) (j : J) {X} (p : B.R.wires.pred X) (hp : (L j).D.sub.mem p) :
    (stagesAction L).eval z (T.enter j p) = T.enter j ((L j).D.eval (z j) p)

/-- Realization property along a designated axis.
Includes the refinement equivalence (`Active.Laws.stage`). -/
structure Active.DLRealization (e : T.Active y) [e.Valid] : Prop extends e.Laws where
  inactive (j : J) (h : j ≠ y) {X} (p : T.unary.pred X) :
    (e.F.bundle X).Clear (e.cut (T.axis j p))
  equivariance (L : T.Level) (z : T.Z) {X} (p : (T.prod J).pred X)
      (hp : (T.stage y L).mem p) :
    (L.map e.base e.m).D.eval (TimeGroup.map (L.map e.base e.m).proj z) (e.onWire p) =
      e.onWire (T.actAt y z p)

/-- Product structure dl:structure, together with
axis action ranks and Galois-grade completion properties. -/
structure DLStructure (T : Tower B) : Prop where
  laws : T.ProductLaws
  stages {J : Type} [Finite J] (L : J → T.Level) : StageStructure L
  models (J : Type) [Finite J] : (T.prod J).Presentations
  limits (J : Type) [Finite J] : T.Successive J
  ground (J : Type) [Finite J] :
    ∃ e : (ofCategory B.R.N).Emb (T.prod J),
      ∀ {X} (p : (T.prod J).pred X), (∃ q, e q = p) ↔ ∀ j, (T.const j).mem p
  density {J : Type} [Finite J] {X} (p : (T.prod J).pred X) (ε : ℝ) (h : 0 < ε) :
    ∃ (q : LieQuotient T.K) (p' : (T.prod J).pred X),
      (T.stages (fun _ => .lie q)).mem p' ∧ dist p p' < ε ∧
        ∀ z, T.act z p = p → T.act z p' = p'
  active {J : Type} [Finite J] (y : J) : ∃ e : T.Active y, e.Valid
  realization {J : Type} [Finite J] {y : J} (e : T.Active y) [e.Valid] : e.DLRealization
  inactive (J : Type) [Finite J] : ∃ e : T.Realization J, e.AllClear

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
