module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! The tile leasing interface for calibration. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror


open scoped Ac

namespace Press

variable {N : Ac} [Tensor N]

structure Lease (τ L : Type) (X : N) where
  q : L → ℤ
  emits : L → ℤ → (τ → Mor X X) → Prop

variable {τ L K : Type} {X Y : N}

def Lease.idle (τ L : Type) (X : N) : Lease τ L X where
  q _ := 0
  emits _ d f := d = 0 ∧ f = (fun _ => aid X)

def Lease.pull (a : Lease τ L X) (p : K → L) : Lease τ K X where
  q x := a.q (p x)
  emits x := a.emits (p x)

def Lease.tensor (a : Lease τ L X) (b : Lease τ L Y) :
    Lease τ L (X ⊗ₒ Y) where
  q x := a.q x + b.q x
  emits x d f := ∃ m n g h, a.emits x m g ∧ b.emits x n h ∧ d = m+n ∧ f = fun t => g t ⊗ₐ h t

/-- Leaseability. -/
abbrev Signs (τ : Type) (N : Ac) :=
  ∀ {L : Type} [AddCommGroup L] {X : N}, Lease τ L X → Prop

structure Signs.Closed (p : Signs τ N) : Prop where
  zero {L : Type} [AddCommGroup L] {X : N} {a : Lease τ L X} :
    p a → a.emits 0 0 (fun _ => aid X)
  idle (L : Type) [AddCommGroup L] (X : N) : p (Lease.idle τ L X)
  pull {L K : Type} [AddCommGroup L] [AddCommGroup K] {X : N} {a : Lease τ L X} :
    p a → ∀ v : K →+ L, p (a.pull v)
  tensor {L : Type} [AddCommGroup L] {X Y : N} {a : Lease τ L X} {b : Lease τ L Y} : p a → p b → p (a.tensor b)

end Press

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
