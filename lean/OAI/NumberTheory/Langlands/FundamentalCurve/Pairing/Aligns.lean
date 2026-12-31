module

public import OAI.NumberTheory.Langlands.FundamentalCurve.See
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift

/-!
# Alignment

Definition `att:approx`, modified:
* Existence of approximations, no families/clearance data needed.
* `Phi` lifts and tropical terms directly.
* Transverse condition by transverse reading of tropical term.
* Works on clustered tubes or ordinary charts, with any orders.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable (L : Orders D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)

omit [Points k] [AddCommGroup P] [Module ℝ P] in
/-- Map from chart into regular functions after deletion. -/
abbrev incCut (s : L.S) : K.A b ⟶ L.O s X := F.cut ≫ L.inc s X

/-- One entry: a lift minus principal, with a test. -/
def Writes (s : L.S) (x : K.TRaw b) (p e : P) (E : Trop k (L.O s X)) : Prop :=
  ∃ d, Phi.LiftOf (K.total b) x d ∧
    L.Trace s X p e (Trop.map (incCut L X F s).hom d - E)

/-- Tensor approximation in mark norm. -/
def Close (t : K.T n) (ε : ℝ) (x : K.TRaw b) : Prop :=
  dist ((m.marking b).mark x) ((m.marking b).goal t) ≤ ε

/-- Approximation proper, with transverse condition. -/
structure Approx (s : L.S) (t : K.T n) (p e : P) (ε : ℝ)
    (E : Trop k (L.O s X)) : Prop where
  writes : ∃ x : K.TRaw b, Close m t ε x ∧ Writes L X F s x p e E
  slim : F.Slim m _ ε E

variable [Lattice P]

/-- Alignment on given support with given envelope. -/
structure Aligns (s : L.S) (ρ : P) (t : K.T n) (p : P) : Prop where
  nonneg : 0 ≤ ρ
  fits : L.Fits s ρ
  approx (ε : ℝ) : 0 < ε → ∃ E, Approx L X F m s t p (ε • ρ) ε E

/-- Aligned pair. -/
def Aligned (t : K.T n) (p : P) : Prop :=
  ∃ s ρ, Aligns L X F m s ρ t p

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
