module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

/-!
# Scalar return iso

A packet-level return `η` for a push `m`, with invertible
images on packets in the tester, enhances: the push's mark
on tester representations is sent back by an iso with the
identity, inducing `η` on evaluation at any packet (with the
chosen marking identification).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory DG

class ReturnLaw : Prop where
  turn {ι : Type} {S : Test ι} (m : S.Push)
      (η : m.move.f ⟶ 𝟭 S.Packet)
      (units : ∀ t, IsIso (S.gen.map (η.app t))) :
    ∃ Γ : S.gen ⋙ m.core.h ≅ m.move.f ⋙ S.gen,
      (∀ a, m.core.arrow (S.gen.obj a) ≫ Γ.hom.app a = S.gen.map (m.s.app a)) ∧
      ∀ C : DGCat.{0},
        ∃ i : (m.mark C).T ≅ (S.Rep C).eta,
          ∀ (X : (S.Rep C).Obj) a,
            (S.atPacket C a).h.map (atV i.hom X) =
              X.h.map (Γ.hom.app a ≫ S.gen.map (η.app a))

end OAI.NumberTheory.Langlands.LatticeModifications.Test
