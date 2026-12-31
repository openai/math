module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Jewel

/-!
# Covariance surface

This API captures changing the state at an interface. A state embedding
is "open" if it allows extension along anchors prescribing values against
new query columns independently. (These columns must be independent off
the original anchors.)

* A state is spread positive definite, receiving an open embedding.
  Its covariance at the interface uses the **full** list of spread
  inputs.
* Operating range: `Margin` (including positivity for interface).
* For a template, weight depends only on this covariance. It is locally
  Lipschitz on the operating range, antitone.

See BSDRank §§9.2–9.3.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix

variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]

/-- Package a scene with all its measurements. -/
structure Arc (M : ModeAlg) (N : Ac.{0}) [Abel N] [Tensor N] [Measured N]
    [TensorMeasured N] where
  P : Palette N
  S : Scene P
  B : Badge P
  L : Meter M P
  meter : L.Sound S
  badge : B.Sound S L
  jewel : L.Jewel S

variable {M : ModeAlg} (D : Arc M N)
variable {m n : Machine D.P} {E : N}
namespace Arc

theorem scene : D.S.Sound := D.meter.scene

abbrev Formula (T : Rule m E) : Prop := Rule.Template D.S D.B T

/-- Displayed covariance. -/
def cov (i : m.Emb n) : M.Sq m.A.pos :=
  (D.L.cov n).submatrix i.a i.a

/-- Free choice on new pins. -/
def Free (i : m.Emb n) : Prop :=
  ∀ ⦃κ : Type⦄ (x : M.Rect κ m.A.pos) (q : M.Rect κ n.pins.pos),
    q * M.entry i.p = x * D.L.queries m.pins →
    ∃ y : M.Rect κ n.A.pos, y * M.entry i.a = x ∧ y * D.L.queries n.pins = q

abbrev Green (n : Machine D.P) := D.L.Green n

/-- Operating range. -/
structure Legal (m : Machine D.P) (X : M.Sq m.A.pos) : Prop where
  spread : D.L.AllSpread m.pins
  margin : M.Margin X (D.L.queries m.pins)

/-- Give state explicit covariance. -/
structure At (i : m.Emb n) (X : M.Sq m.A.pos) : Prop where
  green : D.Green n
  free : D.Free i
  cov : D.cov i = X

open Classical in
/-- The rank function of a template, specified on the operating range. -/
def mass (T : Rule m E) (X : M.Sq m.A.pos) : ℝ :=
  Classical.epsilon fun z =>
    ∃ n, ∃ i : m.Emb n, D.At i X ∧ T.weight D.S i = z

structure Surface : Prop where
  exists_at {m : Machine D.P} {X} : D.Legal m X → ∃ n, ∃ i : m.Emb n, D.At i X
  weight {m n : Machine D.P} {X} {i : m.Emb n} {E} {T : Rule m E} :
    D.Legal m X → D.At i X → D.Formula T → D.mass T X = T.weight D.S i
  lip {m : Machine D.P} {E} {T : Rule m E} : D.Formula T →
    LocallyLipschitzOn {X | D.Legal m X} (D.mass T)
  anti {m : Machine D.P} {E} {T : Rule m E} {X Y} :
    D.Formula T → D.Legal m X → D.Legal m Y → M.PSD (Y - X) →
    D.mass T Y ≤ D.mass T X

end Arc

class SurfaceTheorem : Prop where
  surface {M : ModeAlg} {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
    (D : Arc M N) : D.Surface

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
