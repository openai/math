module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

/-!
# The wage issued by a shelf of passbooks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

structure Stand (b : A.ChartBook σ) (P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)) where
  book (x : A.Rig) : P.Passbook (b.q x).dir

namespace Stand

variable {b : A.ChartBook σ} {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)}
    (a : b.Stand P) (n : Seal.Mode)

abbrev bounty : b.Bounty (P.sec n) := ⟨fun x => (a.book x).issue n⟩

def Valid (dim : ℕ) : Prop := ∀ ⦃x⦄, b.shelf.Active x → (a.book x).Valid n dim

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
