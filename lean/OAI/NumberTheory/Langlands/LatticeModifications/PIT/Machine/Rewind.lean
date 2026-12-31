module

import OAI.CategoryTheory.Langlands.TensorBiadditivity

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.PackWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft

/-!
# Rewind and pay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Supply

variable {I : Type} {M : Machine I} {i : I} {l : Lamps M}

namespace Machine

open CategoryTheory.Langlands

variable {x y : Atom (M.N i) Grade} {A : M.N i}
variable {p q : Pkt (M.N i) Grade} {k : Mor (M.wire i p ⊗ₒ A) (M.wire i q)}

theorem turn_iso (h : x.g = y.g) (d : IsoA (x.aux ⊗ₒ A) y.aux) :
    (M.turn i A x y h d).IsIso := by
  cases x; cases y; cases h
  simp only [turn,tMap_aid,Mor.seq_aid]
  apply Mor.IsIso.seq (IsoA.hom_isIso _)
  apply Mor.IsIso.seq ((tLeft _).map_isIso (IsoA.hom_isIso _))
  exact (IsoA.inv_isIso _).seq ((tRight _).map_isIso d.hom_isIso)

theorem Rewinds.isIso (h : M.Rewinds i p q A k) :
    k.IsIso := by
  obtain ⟨e,h⟩ := h
  choose hs ds eq using h
  let a : Cable _ (M.wire i p ⊗ₒ A) := (Cable.bp _).map (tRight A)
  let b : Cable _ (M.wire i q) :=
    ((Cable.bp _).reindex e).via fun j => (turn_iso (hs j) (ds j)).iso
  have eh : k = (a.iso b).hom :=
    a.ext_out fun j => (eq j).trans (a.incl_compare b j).symm
  rw [eh]; exact IsoA.hom_isIso _

private theorem turn_step {X Y : (M.N i)} (d : IsoA (X ⊗ₒ A) Y)
    (G H : M.N i) (h : G = H) :
    ((tBraid G X).hom ≫ₐ X ◁ₐ (h.rec (aid G) : Mor G H)) ▷ₐ A ≫ₐ
      (tAssoc _ _ _).hom ≫ₐ X ◁ₐ (tBraid H A).hom ≫ₐ (tAssoc _ _ _).inv ≫ₐ d.hom ▷ₐ H =
    (tAssoc G X A).hom ≫ₐ G ◁ₐ d.hom ≫ₐ
      (tBraid G Y).hom ≫ₐ Y ◁ₐ (h.rec (aid G) : Mor G H) := by
  subst H
  simp only [tMap_aid,Mor.seq_aid]
  rw [tBraid_nat,← Mor.seq_assoc _ (X ◁ₐ _), ← Mor.seq_assoc _ ((tAssoc ..).hom ≫ₐ _),
    ← tHexagon]
  simp

set_option backward.isDefEq.respectTransparency.types false in
theorem orient_turn (X Y : M.N i) (g) (d : IsoA (X ⊗ₒ A) Y) :
    (M.orient i ⟨g,X⟩) ▷ₐ A ≫ₐ M.turn i A ⟨g,X⟩ ⟨g,Y⟩ rfl d =
      (tAssoc _ _ _).hom ≫ₐ _ ◁ₐ d.hom ≫ₐ M.orient i ⟨g,Y⟩ := by
  simp only [orient,turn,word,tMap_aid,Mor.seq_aid]
  split
  · exact turn_step _ _ _ _
  · erw [Mor.seq_zero,Mor.seq_zero,zero_tMap,Mor.zero_seq]
    simp

theorem atom_turn (g : (l i).Bright) (P : Plate l)
    (h : x.g = y.g) (d : IsoA (x.aux ⊗ₒ A) y.aux) (r : Slip M i) :
    ((l i).eval.map (M.turn i A x y h d)).push
        ((l i).wr (P.atom i x r) A) =
      P.atom i y r := by
  cases x; cases y; cases h
  rw [Plate.atom, g.wr_push, Active.wr_passive, ← Mor.seq_push, ← AF.map_seq,
    orient_turn]
  erw [AF.map_seq, Mor.seq_push, g.wr_assoc, AF.map_seq, Mor.seq_push, g.wr_iso]
  rfl

theorem Rewinds.packet (h : M.Rewinds i p q A k) (g : (l i).Bright) (P : Plate l)
    {r : p.idx → Slip M i} {s : q.idx → Slip M i}
    (eq : ∀ j k, (p.term j).g = (q.term k).g → r j = s k) :
    ((l i).eval.map k).push ((l i).wr (P.packet i p r) A) = P.packet i q s := by
  obtain ⟨e,h⟩ := h
  rw [Plate.packet, Plate.packet, g.wr_finset]
  apply eq_of_forall_ge_iff
  intro T
  rw [Mor.push_le_iff]
  simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies]
  rw [← e.forall_congr_right]
  refine forall_congr' fun j => ?_
  obtain ⟨hj,d,v⟩ := h j
  rw [← Mor.push_le_iff, eq _ _ hj, g.wr_push, Active.wr_passive, ← Mor.seq_push,
    ← AF.map_seq, v, AF.map_seq, Mor.seq_push, atom_turn g]

theorem Rewinds.padlock {a b : Batch M.N}
    {k : Mor (M.wire i (a i) ⊗ₒ A) (M.wire i (b i))}
    (h : M.Rewinds i (a i) (b i) A k) (g : (l i).Bright) (P : Plate l)
    (r : Region M) :
    ((l i).eval.map k).push ((l i).wr (P.claim (padlock r a) i) A) =
      P.claim (padlock r b) i :=
  h.packet g P fun _ _ e => congrArg (fun d => ticket M i (r i) (undeg d)) e

end Machine

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
