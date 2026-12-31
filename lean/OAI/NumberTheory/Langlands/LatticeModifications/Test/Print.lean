module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read

/-! # Verifying explicit reading formulae on a packet domain -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory DG

variable {ι : Type} (S : Test ι)
    {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (p : S.Packet → Prop) (v : S.Packet → C)
    (u : ∀ {a b}, (a ⟶ b) → (v a ⟶ v b))

structure Ink : Prop where
  id ⦃a⦄ : p a → u (𝟙 a) = 𝟙 _
  comp ⦃a b c⦄ (f : a ⟶ b) (g : b ⟶ c) :
    p a → p b → p c → u (f ≫ g) = u f ≫ u g
  add ⦃a b⦄ (f g : a ⟶ b) : p a → p b → u (f+g) = u f + u g

variable {S v u p} in
def Ink.read (h : S.Ink p v u) : S.Reading C where
  dom := p
  eval :=
    { obj := fun a => v a.1
      map := fun f => u f
      map_id := fun a => h.id a.2
      map_comp := fun {a b c} f g => h.comp f g a.2 b.2 c.2 }
  add := ⟨fun {a b} f g => h.add f g a.2 b.2⟩

structure Print : Prop extends S.Ink p v u where
  valid : toInk.read.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Test
