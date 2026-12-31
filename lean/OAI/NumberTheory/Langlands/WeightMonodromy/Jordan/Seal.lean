module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Fee

/-!
# A small-scale opposition certificate

The prefix flag plus our state equals a multiple of the passive-prefix
flag. We'll use this not just for secrecy on a single scale but for
changing fees and transporting the return.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Analysis.Langlands

variable {P : Pad} {I : Tags} {T : Tube.{0}}

/-- Mass normalized by paper rate. -/
def Paper.entropy (Q : Paper) : H := Q.mass fun n => Real.log (Nat.card (Q.Ω n))

/-- The small-alphabet regime. -/
def Modest (Q : Paper) : Prop := Limited Q.entropy

def covol {W : Type} [AddCommGroup W] (A : Body W) : ℝ :=
  Real.log (Nat.card W) - A.vol

def weight (R : Kernel P) : H := sn (P.rate * fun n => covol (Body.subgroup (R n)))

namespace Sheet
variable {Q : Paper} (S : Sheet T Q I)

def full : Pt T := S.ev (lit ⊤)
def back : Pt T := S.ev (dark ⊥)

end Sheet

structure Seal (S : Sheet T P.paper I) (prefixKer passive : Kernel P)
    (z : Pt T) (m : ℕ) (ρ : H) : Prop where
  bd : Bd z
  payment : ρ + weight passive = m * weight passive
  cert : Near (z + S.flag prefixKer) (m • S.flag passive)

namespace Fee

/-- Simple fee. -/
def flat (R : Kernel P) : Fee P := ⟨R, R, le_rfl, 0⟩

variable (F : Fee P)

/-- Squared norm of the due point. -/
def energy : H :=
  weight F.base + ((F.bonus : H) * F.bonus + 2 * (F.bonus : H)) * weight F.reserve

/-- New payment when going from the flat reserve fee to F and
adding bias of size a. -/
def payment (ρ : H) (a : ℕ) : H := (F.bonus + 1 : H) * ρ + a * F.energy

/-- Prefix kernel and base kernel together generate reserve kernel. -/
def Joint (K : Kernel P) : Prop := K ⊔ F.base = F.reserve

/-- Upgrading the fee is available at this sheet, by a seal
and enough payment for the upgraded fee itself. -/
structure Stamp (S : Sheet T P.paper I) (K : Kernel P) (z : Pt T) (m : ℕ) (ρ : H) : Prop where
  modest : Modest P.paper
  joint : F.Joint K
  proof : Seal S K F.reserve z m ρ
  lower : (F.bonus + 1 : H) * ρ ≤ z ⬝ F.due S

end Fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
