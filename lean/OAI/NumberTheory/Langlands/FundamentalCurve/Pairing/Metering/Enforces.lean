module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.DetectorAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Curve
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board

/-!
# Detector availability

Criterion phrased entirely in terms of form placements and patterns,
for the indicated game setups. Used also for the unary results,
in one-leg notation despite `K.V 1` being canonically identified
with `K.H`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open CategoryTheory Forms Sites Filter Topology HeckeLFunctions HeckeLFunctions.Lift

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}

variable (m : Metering K)

section

variable {V : Type} [AddCommGroup V] [Module ℝ V] [Lattice V] {D : Display k}
  (U : Setup D V) (y : D.Obj (Opposite.op (K.A (K.ord n))))

/-- Anchor form placements: a copy for each leg,
with coherent unary pronunciation by symbols. -/
def Placements (h : K.V n →ₗ[ℝ] Γₘ U.family.O) : Prop :=
  ∀ i : Fin n, ∃ r : K.g.Plan (((K.ord n).c.coord i).toOne),
    ∀ v, ∃ x : ℕ → Phi (K.A (K.ord 1)),
      Tendsto (fun j => (m.marking _).put (x j)) atTop (𝓝 ((m.marking _).embed v)) ∧
      ∃ z : Symbol (U.dec ⟨_, y⟩), z.realize = U.family.atO h _ (Legs.single ℝ i v)

        ∧ ∀ j, z j = Phi.map (CommAlgCat.ofHom (K.g.map r)) (x j)

/-- Detectives available on this setup, given placements and patterns. -/
def Enforces : Prop :=
  ∀ h, m.Placements U y h → U.family.HasPatterns h →
    U.Detective ⟨_,y⟩ h (wtT K.H.quat)

end

/-- Detection on the unary stack (all modes compatible with the marks). -/
structure StackEnforces : Prop where
  stack (o : K.G.Retained) (α) :
    (∀ X, Approvals.approved α X ⊆ (K.g.xMarks K.s o).approvals.approved X) →
    m.Enforces (n := 1) (K.g.xMode K.s α) (K.g.origin _).data

/-- Detection including powers. -/
structure CurveEnforces : Prop extends m.StackEnforces where
  curve (r o) :
    m.Enforces (n := 1) (K.g.cSetup r K.s o) (K.g.board r true _).data
  power (r o P) :
    m.Enforces (n := P.n) (K.g.powerSetup r K.s o P) (K.g.board r true _).data

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
