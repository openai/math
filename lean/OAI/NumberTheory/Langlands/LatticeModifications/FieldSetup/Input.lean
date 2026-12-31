module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cursor
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms
public import OAI.ArithmeticGeometry.Langlands.CpUnram

/-!
# Physical signal inputs for framed strings

This file gives raw formulas (regardless of validity). Standard and dual
components of the representation can be at *different* vertices of a string.
This allows us to always read a line (whether a step is up or down) and directly
recover all lattice and step information, while keeping an explicit relation
with vertex invariants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

/-- Finite gauge determinant loss per coordinate (logarithmic). -/
def loss : ℝ :=
  (∑ᶠ q : Nat.Primes, Real.log ‖(S.shearP q).det.val‖) / Fintype.card S.Main

variable {S}

/-- Adjust the main real homothety to cancel gauge loss; thus the dial gives
exactly the same total determinant budget as without shear. -/
def Dial.mainScale (d : S.Dial) : ℝ :=
  d.mainR - S.loss

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Matrix MGL
local notation "mg" => GeneralLinearGroup.map
local notation "sc" => GeneralLinearGroup.scalar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)
local notation "R" => FrameC p

/-- Characterization of the unramified embedding into Witt constants by compatibility
with the given sector into Qp-bar. -/
def Compatible (f : S.E →+* CpUnram p) : Prop :=
  ∀ x, CpUnram.theta p (f x) = algebraMap (QpBar p) _ (l.τ x)

open Classical in
/-- The coefficient matrix for passing to split columns over frames. -/
def Bf : Fr p S.Main :=
  if h : ∃ f, l.Compatible f then
    mg (algebraMap (AinfQ p (Cp p)) R) (mg (CpUnram.toAinfQ p).toRingHom (mg h.choose S.B))
  else 1

/-- Combination in the rational-coordinate frame. -/
def combine : (S.Rows R × S.Rows R) →* Fr p S.Main :=
  (MulAut.conj (l.Bf)⁻¹).toMonoidHom.comp S.splitW

/-- Vertex degree, i.e. total valuation of the determinant (after reduction). -/
def vertexDeg (x : S.Rows R) : ℤ :=
  ∑ i, Fr.deg (x (S.idxEmb i))

/-- A presentation of geometric inputs; frames and representatives are taken
literally, not quotiented here. -/
@[ext]
structure Plate (_l : S.Scope p) (a : S.QuakeShape) (s : Bool) where
  h : MGL S.n (Adele F)
  z : S.clock.Panel → Rˣ
  vertex : (a.profile s).Vertex → S.Rows R
  aux : (i : S.clock.Aux) → Fr p (Fin (S.aux.dim i + 1))

namespace Plate

variable {l} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s) (d : S.Dial)

def degree : ℤ := vertexDeg (X.vertex (Fin.last _))

def adjust : ℝ :=
  -(logDet X.h).toAdd + Digit.logP p * X.degree + d.bias a.step

def mainΛ : Period S.Main :=
  Period.fromAdele (S.absAdele X.h (X.adjust d) d.mainScale)

def mainRat : GL S.Main ℚ_[p.val] :=
  mg (Adele.padic _) (S.W X.h)

/-- The read frame at a cursor (before scalar correction). -/
def mainAt (c : Cursor.Loc (a.arr s)) : Fr p S.Main :=
  Coil.twist p c.1 (l.combine (X.vertex c.2.1, X.vertex c.2.2))

/-- Folded frame (in rational coordinates). -/
def mainM (u : ℝ) : Fr p S.Main :=
  Fr.rat X.mainRat * sc _ (Coil.main d X.z u) *
    X.mainAt (Cursor.main (a.arr s) p d u)

def main : Traj p S.Main := ⟨X.mainΛ d, X.mainM d⟩

variable (i : S.clock.Aux)

def auxAt (c : ℤ × Bool) : Fr p (S.Idx (some i)) :=
  if c.2 then Coil.twist p c.1 (contragredient (X.aux i)) else 1

def auxM (u : ℝ) : Fr p (S.Idx (some i)) :=
  sc _ (Coil.aux d X.z i u) * X.auxAt i (Cursor.aux p d i u)

def auxΛ : Period (S.Idx (some i)) :=
  Period.fromAdele (Rep.oo _ (d.auxR i))

/-- Multi-summand physical input. -/
def traj : ∀ b : Option S.clock.Aux, Traj p (S.Idx b)
  | none => X.main d
  | some i => ⟨auxΛ d i, X.auxM d i⟩

end Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
