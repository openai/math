module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post

/-!
# Prescribed kind of comparisons for permits
Qualified as `Lamp.Rails`; not the Minting-side `WT.Post.Permits.Rails`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open AG Mint Ordnance WT

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ α β : Type} {X Y : Node R.k}
  [Finite σ]

structure Rails (P : Post A σ α X) (Q : Post B τ β Y) (g : Chord A σ B τ)
    (rel : A.D.Dye α → B.D.Dye β → Prop) (c : Y.Roof X)
    (ride : ∀ i j, (P.q i).Map (Q.q j) → Prop) : Prop where
  goes (i) : ∀ᶠ j in Q.soon, ∃ m, ride i j m
  earns ⦃i j m⦄ : ride i j m →
    m.base = g.width ∧ m.Good ∧ m.Lit ∧
    (P.win i).Square (Q.win j) c m ∧
    P.Hears Q i j g.call rel m ∧
    (g.pin → P.Books Q i j rel m)

lemma Rails.permits {P : Post A σ α X} {Q : Post B τ β Y} {g rel c ride}
    (p : Rails P Q g rel c ride) :
    P.Permits Q g rel c := fun i =>
  (p.goes i).mono fun _ ⟨_,h⟩ => ⟨_,p.earns h⟩

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
