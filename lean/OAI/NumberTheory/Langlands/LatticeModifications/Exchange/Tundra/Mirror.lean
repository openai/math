module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
import OAI.NumberTheory.Langlands.AFBasic

/-! # Reflecting through a spectator album -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra

open Pair
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {y : ActionA E S} {z : (ActionA.regular S).ModData y F}
  {C : TriCat.{0}} {I : Type} {v : Album F C I}
  (s : v.SetUp z d r)


private lemma head (i : I) :
    (v.view i).map s.chair.inv ≫ₐ (s.stage.run i (tUnit S)).inv =
      (v.read i).inv ≫ₐ F.map (tRUnit _).inv := by
  apply (v.read i).hom_epic.cancel.mp
  erw [IsoA.hom_inv_seq, ← s.chair_eq i, Mor.seq_assoc, ← Mor.seq_assoc ((v.view i).map _)]
  erw [← AF.map_seq, s.chair.hom_inv, AF.map_aid, Mor.aid_seq]
  unfold Stage.first
  erw [IsoA.trans_hom, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  rfl


omit [Measured E] [Measured S] in
private lemma grow (ex : F.Exact) {X} (R : Sb X) :
    (F.map (tRUnit X).inv).push (F.sub R) = F.sub ((tRight _).sub R) := by
  rw [← ex.sub_push]
  let i : AI (tRight (tUnit S)) (AF.id S) := ⟨tRUnit, tRUnit_nat⟩
  have e := i.symm.push_sub R
  rw [AF.id_sub] at e
  exact congrArg _ e

lemma mirror {i} {Z} {g : Mor Z v.seed} {R : Sb (v.wire i)}
    (m : ((v.view i).map g).Monic)
    (seen : ((v.view i).map g ≫ₐ (v.read i).inv).range = F.sub R) :
    ((s.hall.view i).map (g ≫ₐ s.chair.inv)).Monic ∧
      ((s.hall.atom i).run (tUnit S)).inv.push ((s.hall.view i).map (g ≫ₐ s.chair.inv)).range =
        F.sub ((tRight _).sub R) := by
  erw [AF.map_seq]
  refine ⟨m.seq (((v.view i).iso s.chair).inv_monic), ?_⟩
  erw [← Mor.range_seq, Mor.seq_assoc, head s, ← Mor.seq_assoc,
    Mor.range_seq, seen, grow s.shared.scale.exact]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
