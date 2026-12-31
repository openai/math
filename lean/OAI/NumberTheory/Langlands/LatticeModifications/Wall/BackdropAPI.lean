module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Follows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScoreTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Size
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage

/-!
# Backdrop theorem interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Scene

namespace Backdrop

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {D : CFF.FunctionField R.k} {T : Finset D.Places}

/-- Local reading on a branch, in the satellite frame. -/
def localTune (b : Backdrop S D T) (β : CFF.Branch F.K R.k D.F) :
    (residual S F).Tune F.osc :=
  ((b.sat β.w).map
    ((D.evalLocal β).toRingHom.codRestrict (unitBall F.K) (D.norm_evalLocal_le_one β))).tune

def dockBound (R : Roster) (m : ℤ) : ℕ :=
  (2 * R.n + 1) * m.toNat * Fintype.card R.E

end Backdrop

/-- The specified legs of a frame have length at most `r`. -/
def LegsBound {k L K A : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [CFF.Curve k L] [NontriviallyNormedField K] [Algebra k K] [NormedCommRing A]
    [NormedAlgebra K A] {U : Finset (CFF.Place k L)}
    (Γ : CFF.Frame K U A) (T : Finset (CFF.Place k L)) (r : ℝ) : Prop :=
  ∀ w ∈ T, ∀ z, Γ.leg w z ≤ r

/-- Spreading of generic framed strings. -/
class SpreadAPI : Prop where
  spread {R : Roster} {S : Shape R} (D : CFF.FunctionField R.k)
      (x : S.RatStrings D.Generic) (w₀ : D.Places) :
      ∃ T, w₀ ∉ T ∧ ∃ b : Backdrop S D T, b.generic.strings = x

class ReadingAPI : Prop where
  path {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {D : CFF.FunctionField R.k}
      {T U} (b : Backdrop S D T)
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (Γ : CFF.Frame F.K U A) (h : T ⊆ U) :
      ∃ x : (residual S F).Path A, b.Reading Γ h x.tune ∧
        (∀ z, x.strings z = (b.localTune (Γ.branch z)).toFramed.strings) ∧
        (∀ i z, x.voltage i z = Γ.slope (fun w => (b.order i w : ℝ)) (Berk.pt z))
  bound {R : Roster} {S : Shape R} (F : FieldOver R.toGround)
      {D : CFF.FunctionField R.k} {T} (b : Backdrop S D T) :
      ∃ c > (0 : ℝ), ∀ {U} (h : T ⊆ U)
        {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
        [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
        (Γ : CFF.Frame F.K U A) {r}, 0 ≤ r → LegsBound Γ T r →
        ∀ {u}, b.Reading Γ h u → u.Size (c*r)

class HarborAPI : Prop where
  dock {R : Roster} {S : Shape R} (F : FieldOver R.toGround)
      {D : CFF.FunctionField R.k} {T} (b : Backdrop S D T)
      {m} (hb : b.Bounded m) (w₀ : D.Places) (hw : w₀ ∉ T) :
      ∃ T', ∃ h' : T ⊆ T', w₀ ∉ T' ∧
      ∃ c > (0 : ℝ), ∀ {U} (h : T' ⊆ U)
        {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
        [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
        (Γ : CFF.Frame F.K U A) {r}, 0 ≤ r → LegsBound Γ T' r →
        ∀ {u}, b.Reading Γ (h'.trans h) u → u.Harbor (c*r) (Backdrop.dockBound R m)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
