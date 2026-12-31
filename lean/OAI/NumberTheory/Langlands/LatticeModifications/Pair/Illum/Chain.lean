module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Invitation

/-! # Nested actor invitations -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

theorem restrict_restrict {A B C D : Ac.{0}} [Tensor A] [Tensor B] [Tensor D]
    (S : ActionA C D) (i : TFun B D) (j : TFun A B) :
    (S.restrict i).restrict j = S.restrict (j.seq i) := by
  dsimp only [ActionA.restrict]
  congr 1
  · funext X a b
    apply IsoA.ext
    dsimp only [BiAF.pre, AF.id, IsoA.trans, IsoA.refl, BiAF.iso, TFun.seq]
    rw [Mor.seq_assoc, ← S.map_seq,Mor.aid_seq]
    rfl
  · funext X
    apply IsoA.ext
    dsimp only [BiAF.pre, AF.id, IsoA.trans,IsoA.symm, IsoA.refl, BiAF.iso, TFun.seq]
    rw [← Mor.seq_assoc, ← S.map_seq,Mor.aid_seq]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
