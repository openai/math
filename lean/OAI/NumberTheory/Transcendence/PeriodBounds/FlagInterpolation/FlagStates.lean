module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagAssignment


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω : Type}

inductive Side where
  | plus
  | minus

def Side.pair (s : Side) (p q : ℤ) : ℤ × ℤ :=
  match s with
  | .plus => (p,q)
  | .minus => (q,p)

def Side.opp : Side → Side
  | .plus => .minus
  | .minus => .plus

variable [Digit] [Arena.Facts]

structure Station (B : Batch Ω) (t : Therm) where
  K : LogScale B.U
  N : ℕ
  W : Square B t

namespace Station

variable {B : Batch Ω} {t : Therm} (S : Station B t)
variable (I : Type) [Finite I]

def const (p : ℤ × ℤ) : ComplexBand B t I := FullBand.cfamily fun _ => S.W.node p

def bottom : ComplexBand B t I := S.const I (-(S.N:ℤ),-(S.N:ℤ))

def top : ComplexBand B t I := S.const I (S.N,S.N)

def edge (s : Side) (p : ℤ) := S.W.node (s.pair p (-(S.N:ℤ)))

def pole (s : Side) : ComplexBand B t I := S.const I (s.pair S.N (-(S.N:ℤ)))

/-- The image at dilution exp(-r). -/
def projectedFlagBand (r : Ω → ℝ) : ComplexBand B t I :=
  S.bottom I ⊔ (S.top I).dial r

/-- The kernel. -/
def hood (r : Ω → ℝ) : ComplexBand B t I :=
  (S.bottom I).dial (-r) ⊓ S.top I

def rate (b : ℝ) (ω : Ω) : ℝ := S.K.height ω ^ b

def bulb (b : ℝ) : ComplexBand B t I := S.projectedFlagBand I (S.rate b)

def veil (b : ℝ) : ComplexBand B t I := S.hood I (S.rate b)

def slot (ξ : Splits) : Fin 3 → ComplexBand B t I :=
  ![S.bulb I ξ.s, S.bulb I ξ.a ⊓ S.veil I ξ.s, S.veil I ξ.a]

variable {I}

/-- Membership in the full interval being split (on the macro complex
StateSpace). All these interval statements concern Maxwell states. -/
structure Inside (x : ComplexBand B t I) : Prop where
  mx : x.Maxwell
  lo : S.bottom I ≤ x
  hi : x ≤ S.top I

/-- Unframed lineup on one side. -/
def rim (s : Side) (d : I → ℤ) : ComplexBand B t I :=
  FullBand.cfamily fun i => S.edge s (d i)

/-- A side of an assignment (read in one adapted frame). -/
def IsFace (s : Side) (F : Tape (UltraGerm B.U ℂ) I) (x : ComplexBand B t I) : Prop :=
  ∃ (_ : Fintype I) (_ : DecidableEq I) (d : I → ℤ) (A : Ω → Matrix I I ℂ),
    Shows F d (matrixGerm B.U A) ∧ S.K.log.All .sub (matrixGerm B.U A) ∧
    S.K.log.All .sub (matrixGerm B.U A)⁻¹ ∧ x = (S.rim s d).wire A

open Classical in
def face (s : Side) (F : Tape (UltraGerm B.U ℂ) I) : ComplexBand B t I :=
  if h : ∃ x, S.IsFace s F x then h.choose else S.bottom I

def combine (ξ : Splits) (x : Fin 3 → ComplexBand B t I) : ComplexBand B t I :=
  (x 0 ⊓ S.slot I ξ 0) ⊔ (x 1 ⊓ S.slot I ξ 1) ⊔ (x 2 ⊓ S.slot I ξ 2)

def flash (ξ : Splits) (F : Fin 3 → Tape (UltraGerm B.U ℂ) I) : ComplexBand B t I :=
  S.combine ξ fun r => S.face .plus (F r)

def flame (ξ : Splits) (F : Fin 3 → Tape (UltraGerm B.U ℂ) I) : ComplexBand B t I :=
  S.flash ξ F ⊔ (S.flash ξ F).conj

def eta (b : ℝ) : ℝ := (hot S.K S.W b).toReal / (2 * t.width)

open Classical in
/-- The simultaneous assignment of *Arithmetic estimates* Theorem 5.2 and *p-adic Schanuel* Proposition 9.1. -/
def assignedFlags (ξ : Splits) : Lamp B t where
  ηs := S.eta ξ.s
  ηa := S.eta ξ.a
  state {I} _ X :=
    letI := Fintype.ofFinite I
    (S.flame ξ (fun r => push (tilt S.K X.wt)⁻¹ (X.flag r))).wire fun ω => realD (S.K.height ω) X.wt

end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
