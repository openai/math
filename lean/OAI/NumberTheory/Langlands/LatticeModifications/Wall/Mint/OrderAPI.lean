module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MarketAPI

/-! # Ordering a voucher with prescribed (not necessarily pure) K representative -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG

universe v

namespace City
variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
      {A : Type} [Preorder A] {T : Node.Tower R.k A}

def Honors (C : City S σ T) :=
  ∀ {a} (x : (T.obj a).K) (j : ℕ),
    ∃ b, ∃ h : a ≤ b, ∃ (i : C.cells b) (s : C.Script i),
      Priced (C.q i) s j ∧ (C.win i).Matches s j ((T.step h).kPull x)
end City

class OrderAPI (R : Roster) : Prop where
  honors {S : Shape R} {σ : Type} [Finite σ]
      {A : Type} [Preorder A] {T : Node.Tower R.k A}
      (C : City.{v} S σ T) [C.Wealthy] (g : C.Gates) : C.Honors

alias City.honors := OrderAPI.honors

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
