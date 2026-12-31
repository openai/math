module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Swatch

/-!
# Testing a post on a coin
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}

variable (P : Post A σ Unit X)

def dye (δ) (x : A.D.CoinProbe) :=
  Dye.one δ (flood P.U x.plaque)

def Tests (x : A.D.CoinProbe) :=
  x.V ≤ P.U ∧ A.D.plaques.Coin x.V P.O x.plaque

variable {P} {b : A.ChartBook σ}

lemma Valid.tests (v : P.Valid b) : ∀ᶠ x in A.D.fine, P.Tests x :=
  ⟨_,v.co.mem_nhds,_,v.compact,v.pitch,fun _ _ s _ c => ⟨s,c⟩⟩

lemma Valid.ok (v : P.Valid b) {x} (h : P.Tests x) (δ) : P.Ok (P.dye δ x) :=
  Dye.ok_one δ (h.2.pay v.patrol v.co h.1)

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
