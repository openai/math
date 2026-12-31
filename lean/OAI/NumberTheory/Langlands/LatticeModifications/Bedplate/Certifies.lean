module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic

/-!
# Certified period pairs on seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open CategoryTheory DG TriCat Widen

variable {ι : Type} {L : Lab ι} {G : Graph} (S T : Bedplate L G)

/-- Loops certified as cuff periods on the seed at that vertex. -/
def Certifies (r : ℝ) {i} (p d : G.edge i i) : Prop :=
  ∀ ⦃θ⦄, S.Widening T r θ → ∀ ⦃q : T.gen ⟶ S.gen.post θ.h⦄, Pinned q →
    CuffPair (C := T.C.triCat) (T.gen.map p) (q.app i) (T.gen.map d)

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
