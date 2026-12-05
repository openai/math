module

public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Monopole.QuaternionBasic
public import OAI.Yamabe.Monopole.GaugeAlgebra
public import OAI.Yamabe.Monopole.SpinorSpace
public import OAI.Yamabe.Monopole.SpinSD

/-! The solder form, a rotation connection and a self-dual curvature prescription specify the monopole equation. -/

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (X)

/-- Solder + spin connection + curvature prescription. -/
structure Equation where
  solderForm : Solder X E4
  /-- An element of `Connection X SO4`. -/
  rotationConnection : X → TangentFiber X →L[ℝ] (ImaginaryQuaternion × ImaginaryQuaternion)
  prescription : X → Spinor → DualityComponents GaugeAlgebra

end

namespace Equation

abbrev metric (q : Equation X) : Riemannian X := q.solderForm.metric

instance : Inhabited (Equation X) := ⟨⟨0, 0, 0⟩⟩

variable {q r p : Equation X} {s t : Set X}

theorem ext (hθ : q.solderForm = r.solderForm)
    (hα : q.rotationConnection = r.rotationConnection) (hrx : q.prescription = r.prescription) :
    q = r := by
  cases q; cases r; congr

/-- Agreement of background data on a set. -/
structure AgreesOn (q r : Equation X) (s : Set X) : Prop where
  theta : EqOn q.solderForm r.solderForm s
  alpha : EqOn q.rotationConnection r.rotationConnection s
  prescription : EqOn q.prescription r.prescription s

theorem AgreesOn.refl (q : Equation X) (s : Set X) : q.AgreesOn q s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem AgreesOn.symm (h : q.AgreesOn r s) : r.AgreesOn q s :=
  ⟨h.theta.symm, h.alpha.symm, h.prescription.symm⟩

theorem AgreesOn.trans (h : q.AgreesOn r s) (k : r.AgreesOn p s) : q.AgreesOn p s :=
  ⟨h.theta.trans k.theta, h.alpha.trans k.alpha, h.prescription.trans k.prescription⟩

theorem AgreesOn.mono (h : q.AgreesOn r t) (hst : s ⊆ t) : q.AgreesOn r s :=
  ⟨h.theta.mono hst, h.alpha.mono hst, h.prescription.mono hst⟩

theorem agreesOn_univ : q.AgreesOn r univ ↔ q = r := by
  constructor
  · intro h
    exact ext ((eqOn_univ _ _).mp h.theta) ((eqOn_univ _ _).mp h.alpha) ((eqOn_univ _ _).mp h.prescription)
  · rintro rfl
    exact AgreesOn.refl _ _

/-- Pack a family into a single equation on a manifold with parameters. -/
def pack {P : Type} [TopologicalSpace P] (q : Param P → Equation X) : Equation (Param P × X) where
  solderForm x := (q x.1).solderForm x.2
  rotationConnection x := (q x.1).rotationConnection x.2
  prescription x := (q x.1).prescription x.2

/-- View an equation with parameters as a family. -/
def slice {P : Type} [TopologicalSpace P] (q : Equation (Param P × X)) (t : Param P) :
    Equation X where
  solderForm x := q.solderForm (t,x)
  rotationConnection x := q.rotationConnection (t,x)
  prescription x := q.prescription (t,x)

end Equation

end Yamabe.Monopole

end

end

end OAI
