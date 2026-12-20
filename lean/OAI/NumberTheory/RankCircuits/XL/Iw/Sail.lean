module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Wind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable (W : Kq p →* End ℤ_[p] H) (J : ι → End ℤ_[p] H)

/-- Diamond product in specified order. -/
def jprod (l : List ι) (e : ι → ℕ) : End ℤ_[p] H :=
  (l.map fun i => J i ^ e i).prod

variable [Fintype ι] [DecidableEq ι]

/-- Ordered norm sum over a box of side length `k`. -/
def orderedNorm (k : ℕ) (l : List ι) : End ℤ_[p] H :=
  ∑ e : (Fin 3 → Fin k) × (ι → Fin k),
    W (genpow p (fun i => e.1 i)) * jprod J l (fun i => e.2 i)

/-- The norm-surjectivity axiom. -/
def Sail (n : ℕ) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ x ∈ M, p.val • x = 0 → FixedBall W 2 x → (∀ i, J i x = x) →
  ∃ v ∈ M,
    p.val ^ (n+1) • v = 0 ∧
    FixedBall W (n+2) v ∧
    (∀ i, (J i ^ (p.val ^ n)) v = v) ∧
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧
      p.val ^ n • orderedNorm W J (p.val ^ n) l v = x

end OAI.NumberTheory.RankCircuits.XL.Iw
