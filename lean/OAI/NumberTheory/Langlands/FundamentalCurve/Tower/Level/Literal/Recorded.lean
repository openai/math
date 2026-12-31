module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Attainment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Hush
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Refrain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee

/-!
# Recordings with accurate price
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X : L.Spool}
variable {d : Type} [Fintype d]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K]

abbrev meter (L : T.Level) := L.score.meter B.k

variable {P : Permission L.ground.Z} {w : B.pool.Word}

/-- Safe-sequence price bound. -/
def Quiet (s : ListOn P)
    (D : Trop B.k (Screen L P.n)) (x y : Screen L P.n) (ε : ℝ) : Prop :=
  ∀ p : ℕ → Poses L P.n, (∀ i, Permission.Safe s (p i)) →
    Hushed (meter L) L.transverseFee (sequence ratio view p) D x y ε

variable {a : Instrument n d X}

/-- Roll coefficients in the chart. -/
def Roll.cut (R : Roll a w) : a.C →ₐ[B.k] Screen L n :=
  (sheet L n w).val.comp R.ink

def Roll.sound (R : Roll a w) (f : Script (d → ℚ)) (r : Framed.Route d a.C) :
    Trop B.k (Screen L n) :=
  Trop.map R.cut (f.song a.frame r)

/-- Preliminary approximation on one word -/
def Recorded (s : ListOn P) (t : Tens P.n L.height) (h ρ : Profiles P)
    (d₀ : Dial) (ε : ℝ) : Prop :=
  ∃ (N : ℕ) (d : Type) (_ : Fintype d) (f : Script (d → ℚ))
    (w : B.pool.Word) (X : L.Spool) (a : Instrument P.n d X) (R : Roll a w)
    (A : Annex L) (α : Accent A P.n d) (z : a.C) (r : Framed.Route d a.C)
    (x y : sheet L P.n w),
    0 < N ∧
    Tuned A a α z ∧ d₀.rel a.frame z r ∧
    dist ((N : ℝ)⁻¹ • f.tensor α) (A.embedT t) < ε ∧
    Passes s N h (ε • ρ) x y ∧
    Quiet s (R.sound f r) x y (N * ε)

/-- The tail inference of attainment: turn recordings to approximations. -/
def Repeal (P : Permission L.ground.Z) : Prop :=
  ∀ {s : ListOn P} {t h ρ d₀ ε}, Recorded s t h ρ d₀ ε → Takes s t h ρ d₀ ε

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
