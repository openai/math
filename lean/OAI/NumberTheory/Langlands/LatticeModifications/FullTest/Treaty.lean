module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Surface

/-!
# Trimming contract
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission

variable {I : Type} {M : Machine I}

/-- The short initial part of a drawer. -/
def starter (l : Lane) (b j : ℕ) := l.makeCell b j (4*(l.n+1))

namespace Stock
variable (S : Stock M)

def Starts (l : I → Lane) : Prop :=
  ∀ b j, Drawer S.U S.s.K S.F l S.w.roles b j →
    ∀ A, S.Used A → (∀ᶠ i in S.U.f, A i ⊆ starter (l i) (b i) (j i)) → S.policy A

structure Easy : Prop extends S.Ideal where
  starts : ∃ l, Leading S.U S.s.K S.F l ∧ S.Starts l

end Stock

class TreatyLaw : Prop where
  easy {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) {π} :
    (stock P π).Easy → (stock P π).Arsenal s

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
