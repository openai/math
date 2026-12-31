module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Pad
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Range
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Photons
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
public import OAI.NumberTheory.Langlands.EquivDefs
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.DarkCabinet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Jet test API: splice cohomology into shooting

Supply ingredients of the jet inequality (`Flashes`:
Euler comparison and movement estimates) from diagonal
geometry (`Card`, `Link` and related input data).

`SpliceAPI` is for a fixed
*pair* of legs; we'll apply it to pairs in a mosaic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Forms

section
variable {C : Ac.{0}} [Tensor C] [Abel C]

def chord {k : Type} [Field k] [Algebra K0 k] (k₀ : Scalars C k) : Target C where
  scalar a := tScalar (k₀ (algebraMap K0 k a))
  short := ShortExactA

variable [Serre.Available.{0}] [Measured C] [TensorMeasured C]
  {U S : Scope C}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}

/-- Work at the unary vertex V. A fresh comparison out of V,
and a link between the fresh cards. -/
def Partner {t : CohomTape C} (V : Site P t) (x : Port P P₁) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ (p : Nat.Primes) (K : Card P t p m) (K₁ : Card P₁ t p m),
      V.Adds K.toSite ∧ Nonempty (K.Link K₁ x.m x.j)

/-- Partners for a pair of axis projections. -/
def Loft (x : Port P P₁) (y : Port P P₂) : Prop :=
  ∃ (t : CohomTape C) (V : Site P t),
    V.s.wire.IsEquiv ∧ V.s.wire.Scales 1 ∧ Partner V x ∧ Partner V y
end

class SpliceAPI [Division] [Serre.Available.{0}] : Prop where
  flashes {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {U S : Scope C} {R R₁ R₂ R' : Arith} [R.Compatible] [R₁.Coherent] [R₂.Coherent] [R'.Coherent]
    {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
    {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
    [Points k] [Points.FramesAPI k] [Points.HeightAPI k]
    {s' : Scalar R'} {L : TFun R.B R'.B}
    {x : Port P P₁} {y : Port P P₂} :
    Light C → Cabinet P (ink P k₀) s' (chord k₀) L →
    (∀ X, U.sys.mass X = len C X) → S.F.Exact →
    OpenShutter P → OpenShutter P₁ → OpenShutter P₂ →
    Orbit.Range x y → Loft x y →
    Side k₀ x y → Flashes k₀ (portrait s' L) x y

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
