module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic

public import OAI.NumberTheory.Langlands.DG.Discrete

/-!
# Single-price determination by seed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open CategoryTheory DG

variable {ι : Type} {L : Lab ι} {G : Graph}

structure Single (S : Bedplate L G) : Prop where
  unique {z} (hz : z ∈ L.tube) {D : DGCat.{0}} [Stable D] {Q : Price D.triCat}
    (qc : Q.DirectComplete) {F J : S.C ⟶ D}
    (f : (S.price z).MapBounded Q F.h) (j : (S.price z).MapBounded Q J.h)
    (e : S.gen.post F.h ≅ S.gen.post J.h)
    (n : ∀ i k, D.NoNeg (J.h.obj (S.gen.obj i)) (J.h.obj (S.gen.obj k))) :
    F = J ∧ ∃ u : F.h ≅ J.h, ∀ i, u.hom.app (S.gen.obj i) = e.hom.app i

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
