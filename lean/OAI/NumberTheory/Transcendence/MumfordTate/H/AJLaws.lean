module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJStatement

/-! # Solvability laws in the geometric setting -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Cell

section
variable {k : Type} [Field k] [NumberField k]

def model (X : SchFT k) (a : ℕ) (s : k →+* ℂ) : Space (Γ s) where
  arch := Arch X a s
  et := Et X a s
  toEt p := ((single X).geomBETZ (landsQ s) p (degree a)).toAddMonoidHom

def models (a : ℕ) (s : k →+* ℂ) (B : Space (Γ s)) : Prop :=
  ∃ X, model X a s = B

end

class Laws : Prop where
  good {k : Type} [Field k] [NumberField k]
    (X : SchFT k) (a : ℕ) (s : k →+* ℂ) (p : Nat.Primes) :
    (Et X a s p).Good
  solver {k : Type} [Field k] [NumberField k]
    (X : SchFT k) [Smooth X.π] [IsProjective X.π] (a : ℕ) (s : k →+* ℂ) :
    Space.Solver (models a s) (model X a s)
  pullF {k : Type} [Field k] [NumberField k] {s : k →+* ℂ} {i p : ℤ}
    {X Y : Cell (SchFT k)} (f : X ⟶ Y) {y} (hy : y ∈ Y.F s i p) :
    pullB (Sp.pt s) ℂ i f y ∈ X.F s i p

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
