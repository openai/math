module

public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Monopole.DefectCurrent
public import OAI.Yamabe.Monopole.AlmostKahlerDef
public import OAI.Yamabe.Monopole.DualityComponentsDefs
public import OAI.Yamabe.Manifolds.Solder.Forms

namespace OAI

/-!
Data for the frame calculation. `Frame` describes an adapted frame
locally presenting all matter, gauge and geometric fields. `FrameIdentitiesAt` at a
point asks for exterior derivative identities there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev FormAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (σ : Form X V n) (x : X) : Prop :=
  ((1 : VectorBundle X V).forms n).SmoothSectionAt ⊤ σ x

variable (X) in
structure Frame where
  e : Solder X E4
  α : Form X ℝ 1
  h : X → ℝ
  N : Form X ℂ 3
  A : X → E →L[ℝ] GaugeAlgebra
  G : Form X GaugeAlgebra 2
  v : X → Spinor
  U : Form X Spinor 1

namespace Frame

variable (f : Frame X)

def W : Form X ℝ 2 :=
  fun x => TwistedAlmostKahler.omega (f.e x)

def H : Form X ℂ 2 :=
  fun x => f.h x • TwistedAlmostKahler.beta (f.e x)

def F : X → DualityComponents GaugeAlgebra :=
  f.e.sd f.G

def wedgeCoefficients (x : X) : Calibration.WedgeCoefficients :=
  TwistedAlmostKahler.wedgeCoefficients (f.e x) (f.N x)

def D (x : X) (p : E) : Spinor → Spinor :=
  both (f.A x p) (Alternating.to1 (f.α x) p)

def R (x : X) (p q : E) : Spinor → Spinor :=
  both (f.G x ![p,q]) (f.W x ![p,q])

def u (x : X) : E →L[ℝ] Spinor :=
  Alternating.to1 (f.U x)

def w (x : X) (i : Fin 4) : Spinor :=
  f.u x (f.e.frame x i)

structure FrameIdentitiesAt (x : X) : Prop where
  inv : (f.e x).IsInvertible
  sw : FormAt f.W x
  sh : FormAt f.H x
  sv : SmoothAt ⊤ f.v x
  su : FormAt f.U x
  dw : exteriorDerivative f.W x = 0
  dh : exteriorDerivative f.H x + I • Alternating.scalarWedge (f.α x) (f.H x) = f.h x • f.N x
  nab (p) : f.u x p = diff f.v x p + f.D x p (f.v x)
  curv (p q) : f.R x p q (f.v x) = exteriorDerivative f.U x ![p,q] +
    (f.D x p (f.u x q) - f.D x q (f.u x p))

def J₁ (φ : Spinor → ℂ) : Form X ℝ 3 :=
  fun x => curr₁ φ (f.W x) (f.H x) (f.v x) (f.U x)

def J₂ (θ : Spinor → Spinor →L[ℝ] ℝ) : Form X ℝ 3 :=
  fun x => curr₂ θ (f.W x) (f.v x) (f.U x)

end Frame

/-- Complex torsion contribution. `b` consists of the four torque
components, `(N ∧ e^i)(frame)`. -/
def torsionTerm (B : Spinor → Spinor →L[ℝ] ℂ)
    (b : Calibration.WedgeCoefficients) (v : Spinor) (w : Fin 4 → Spinor) : ℂ :=
  ∑ i, b i * B v (w i)

def dj₁ (φ : Spinor → ℂ) (h : ℝ) (b : Calibration.WedgeCoefficients)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : ℝ :=
  2 * (delta eta v w F +
    h * (torsionTerm (tau φ) b v w + gamma (tau φ) v w F).re)

def dj₂ (θ : Spinor → Spinor →L[ℝ] ℝ)
    (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : ℝ :=
  2 * delta θ v w F

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
