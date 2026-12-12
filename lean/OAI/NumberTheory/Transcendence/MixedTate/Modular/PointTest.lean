module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Packet
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Frames
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# Testing compact homology by newforms

We use `Elliptic.CurveModel` as presentation for the compact modular
curve over ℚ. This is specified by actual analytic uniformization, with
q-expansion rationality condition (μ-model uniformization). The point
convention is taken via the Fricke change of variable.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Cell Elliptic Analytic

/-- Level-point uniformization, via Fricke. -/
def pointUnif {N : ℕ} (S : CurveModel N) (z : ℍ) : S.X.pt Qc :=
  S.inc.pt (S.u (toReal (W N) • z))

/-- A Betti test matrix on compact homology corresponds to testing by
the eigendifferentials `2πi f dz` at level-point uniformization.
Rows are Betti cohomology coordinates; the condition says that on
smooth simplices the class is given by integration. -/
def PointTest {O : Orbit} (S : CurveModel O.level)
    {J : Type} [Fintype J]
    (r : (single S.X).Frames (algebraMap ℚ ℂ) 1 J) (T : Matrix O J ℂ) : Prop :=
  ∀ f : O, ∃ α : Form (S.X.pt Qc), α.HasDeg 1 ∧ Form.d α = 0 ∧
    (∀ z : ℍ, α.eval (pointUnif S ∘ ofComplex) (z : ℂ) =
      (tau * f.val z) • Ext.ι (ContinuousLinearMap.id ℝ ℂ)) ∧
    (Betti.restrictSmooth ℂ _).H 1
      (singleB Qc ℂ 1 S.X (∑ j, T f j • r.bc j)) =
        Form.integralClass 1 α

end OAI.NumberTheory.Transcendence.MixedTate.Modular
