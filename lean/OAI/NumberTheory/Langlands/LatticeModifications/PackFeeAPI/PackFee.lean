module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessBasic

/-! # Interface: packing fees -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Cable

/-- Relative determinant for a block-diagonal change of socket. -/
class PackFeeAPI (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] : Prop where
  pack [PerfectRing k p]
    {X : Space k} {G : GD X} [PerfectLocal p X] [PerfectLocal p G.arr]
    {n m : ℕ} {L E : Type} [Fintype L] [Fintype E]
    (r : Shelf (Fin n) m E L)
    {a b : L → Socket p G m E} {v : ∀ l, Pass (a l) (b l)}
    {w : ℕ} (hv : ∀ l, (v l).Narrow w) :
    (r.packPass v).fee = ∑ l, (v l).fee

end OAI.NumberTheory.Langlands.LatticeModifications
