module

public import OAI.NumberTheory.Langlands.FRep.Fixed
public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.WD.ClassDefs

/-!
# Local Euler factors for Weil–Deligne pairs

We conventionally use geometric Frobenius (degree −1).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
  [WeilDegree W] (D : WD k W)

/-- Inertia fixed part of ker N. -/
@[instance_reducible] def eulerPart : FRep k W :=
  D.ker.fixed (inertia W)

/-- Euler polynomial (reverse characteristic polynomial). -/
def euler : Polynomial k :=
  D.eulerPart.euler (frob W)⁻¹

/-- Geometric Euler roots, in the ground field. -/
def eulerRoots : Multiset k :=
  D.eulerPart.roots (frob W)⁻¹

/-- Unramified pair. -/
def Unramified : Prop :=
  D.N = 0 ∧ inertia W ≤ D.r.ρ.ker

namespace Class

variable (x : Class k W)

/-- Inertia fixed part of ker N. -/
def eulerPart : FRep.Class k W := x.out.eulerPart.cl

/-- Euler polynomial. -/
def euler : Polynomial k := x.out.euler

/-- Geometric Euler roots, in the ground field. -/
def eulerRoots : Multiset k := x.out.eulerRoots

/-- Unramified. -/
def Unramified : Prop := x.out.Unramified

end Class
end OAI.NumberTheory.Langlands.WD
