module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand

/-! # Filler stand at bad widths -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ] {b : A.ChartBook σ} {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)}

def Stand.filler (s : b.Stand P) (Q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)) : b.Stand Q :=
  ⟨fun x => ⟨(s.book x).till,⟨fun _ => (Stable.zero (C := (s.book x).till.home.C)).choose,
    fun _ => 𝟙 _⟩⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
