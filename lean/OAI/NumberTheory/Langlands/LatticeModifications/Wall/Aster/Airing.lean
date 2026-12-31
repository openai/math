module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Year.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Dulling

/-!
# Airing WK charges
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Stars Ordnance Filter Setting

variable {R : Roster} {S : Shape R} {A : Ordnance S} [ReelBase R]
  {i : R.I} {j : ℕ}

structure Airing (A : Ordnance S) where
  a : ℕ
  q : Year A a
  P : A.D.Batch
  c : P.I → ℂ
  K : Finset ℤ
  k : ℤ
  test (u) : q.Key (P.V u) (P.plaque u)
  large : R.band a ⊆ K.image (· + k)

namespace Airing

variable (m : Airing A)

abbrev Row := m.P.I × m.K

abbrev factor := m.P.factors m.K m.c

abbrev dye (u : m.Row) :=
  Dye.one (u.2.val + m.k) (Plaques.flood m.q.lock (m.P.plaque u.1))

abbrev sum (w : (m.q.node i Unit).K) : Ledger A i :=
  ∑ u, m.factor u • m.q.hear i (m.dye u) w

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

/-- WK casting the j-part (other grades arbitrary), possibly after year upgrade. -/
def Casts (j : ℕ) (α : (m.q.node i Unit).E) (w : (m.q.node i Unit).K) :=
  ∃ (t : Year A m.a) (h : m.q ≤ t), (Year.step h i Unit).pull (EO.part j (EO.charge w)) =
    (Year.step h i Unit).pull (EO.part j α)

/-- All such WK casts give the indicated Ledger value (after sifting). -/
def Decodes (j : ℕ) (α : (m.q.node i Unit).E) (g : Ledger A i) :=
  ∀ ⦃w⦄, m.Casts j α w → ∀ᶠ s in atTop, m.sum (Node.sift R.p j (X := m.q.node i Unit) s w) = g

lemma casts {α : (m.q.node i Unit).E} {w : (m.q.node i Unit).K}
    (e : EO.part j (EO.charge w) = EO.part j α) : m.Casts j α w :=
  ⟨_,le_rfl,by rw [e]⟩

end Airing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
