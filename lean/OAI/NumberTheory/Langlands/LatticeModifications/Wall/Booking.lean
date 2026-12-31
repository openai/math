module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tunnel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker

/-!
# Coherent prices on further refinements

A measurement leaf can 'book' a vertical fee map to a rig. This allows
realizing a finite number of chamber comparisons on a common refinement
with *the same* choice in each comparison.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {R : Roster} {S T : Shape R}
    {A : Ordnance S} {B : Ordnance T} {σ τ ρ : Type}

namespace Ordnance

structure Booking (A : Ordnance S) (P : Counter S σ) where
  atRig : (Y : A.Rig) → (VDivR P.M.param →ₗ[ℝ] VDivR Y.farm.param) → Prop

variable {P : Counter S σ} {Q : Counter T τ}

namespace Booking

def Unique (x : A.Booking P) :=
  ∀ ⦃Y f g⦄, x.atRig Y f → x.atRig Y g → f = g

inductive Pass (x : A.Booking P) : ∀ {T : Shape R} {B : Ordnance T} {Q : Counter T τ},
    B.Booking Q → P.Map Q → Prop where
  | mk {Q : Counter S τ} {y : A.Booking Q} {f : P.Map Q}
      (lift : ∀ ⦃Y g⦄, y.atRig Y g → x.atRig Y (g.comp f.fee)) : Pass x y f

/-- A rig's canonical booking. -/
def rig (X : A.Rig) (price : (σ → ℝ) →ₗ[ℝ] EPicR X.farm.special.gd) :
    A.Booking (⟨X.O,X.farm,price⟩ : Counter S σ) where
  atRig Y f := ∃ a : X.Arrow Y, a.transplant.fee = f

end Booking
end Ordnance


/-- A finite composition of maps with geometric witnessing roofs. -/
inductive Counter.Map.Subway :
    ∀ {S T : Shape R} {σ τ : Type} [Finite σ] [Finite τ]
      {P : Counter S σ} {Q : Counter T τ}, P.Map Q → Prop where
  | of_tunnel {S T : Shape R} {σ τ : Type} [Finite σ] [Finite τ]
      {P : Counter S σ} {Q : Counter T τ} {f : P.Map Q} {r}
      (h : f.Tunnel r) : Subway f
  | of_refine {S T : Shape R} {σ : Type} [Finite σ]
      {P : Counter S σ} {Q : Counter T σ} {f : P.Refine Q}
      (h : f.Nice) : Subway f.toMap
  | comp {S T U : Shape R} {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
      {P : Counter S σ} {Q : Counter T τ} {W : Counter U ρ} {f : P.Map Q} {g : Q.Map W}
      (hg : Subway g) (hf : Subway f) : Subway (g.comp f)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
