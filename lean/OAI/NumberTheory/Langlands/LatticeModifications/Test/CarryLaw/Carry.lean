module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
public import OAI.NumberTheory.Langlands.DG.Post

/-!
# Carrying packet relief
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Collapse


/-- Compatibility of relief with precomposition (along a packet relief
square) and with changes of coefficients. -/
class CarryLaw : Prop where
  pre {ι κ : Type} {S : Test ι} {T : Test κ}
    (m : S.Push) (n : T.Push) {d : ℕ} (r : T.Rich d)
    (F : Enh S.T T.T) (A : S.Packet ⥤ T.Packet) [A.Additive] :
    Nonempty (S.gen ⋙ F.h ≅ A ⋙ T.gen) →
    (∃ i : m.move.f ⋙ A ≅ A ⋙ n.move.f,
        ∀ p, A.map (m.s.app p) ≫ i.hom.app p = n.s.app (A.obj p)) →
    ∀ C : DGCat.{0}, (n.mark C).Backs (m.mark C) (F.pre C).h
  post {ι : Type} {S : Test ι} (m : S.Push) {C D : DGCat.{0}} (F : Enh C D) :
    (m.mark C).Backs (m.mark D) (F.post S.T.bar).h

end OAI.NumberTheory.Langlands.LatticeModifications.Test
