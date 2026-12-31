module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Amplified span calculus: definitions

Low transport will give spans common to all poses at a given tier,
fitting the pairs of unscored/scored cuts there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {N : Ac.{0}} [Tensor N]

variable {X Y : FB C}

abbrev Cut (X : FB C) := Sb (gen C X)

def area (X : FB C) := len _ (gen C X)

def rect (S : Cut X) (T : Cut Y) : Cut (X ⊗ₒ Y) := S.tensor T

def ship (f : Mor X Y) (S : Cut X) : Cut Y := ((gen C).map f).push S

/-- Spectator is a (lift of a) wire. -/
def Wired (J : TFun N (FB C)) (Y : FB C) : Prop := ∃ w, Nonempty (IsoA (J w) Y)

structure Span (X : FB C) where
  A : FB C
  B : FB C
  K : FB C
  j : Mor K (X ⊗ₒ A)
  k : Mor K (X ⊗ₒ B)
  jm : j.StrictMono
  km : k.StrictMono

namespace Span

structure Rates (L : Span X) (J : TFun N (FB C)) (r : ℝ) : Prop where
  left : area L.A = r
  right : area L.B = 1
  wire : Wired J L.B

/-- The span matches these cuts to fractional accuracy `q`: a common subcut
of the core fits into both amplifications and accounts for at least a fraction
`q` of both ranks. -/
def Fits (L : Span X) (q : ℝ) (S T : Cut X) : Prop :=
  ∃ U, ship L.j U ≤ rect S ⊤ ∧ ship L.k U ≤ rect T ⊤ ∧
    q * (rk S * area L.A) ≤ rk U ∧ q * (rk T * area L.B) ≤ rk U

end Span
end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
