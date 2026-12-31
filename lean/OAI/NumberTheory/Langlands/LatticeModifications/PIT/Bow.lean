module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pairing
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Squares on words

A step on the left piece of a slot split commutes with feeding the right
piece as spectator. The bow is the merge with spectator, over a battery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

namespace Slots

section

variable {N : Ac.{0}} [Tensor N] {R L L' A A' Y E : N}

private theorem natural (f : Mor E (Y ⊗ₒ E)) :
    (tAssoc R L E).hom ≫ₐ R ◁ₐ (L ◁ₐ f) =
      (R ⊗ₒ L) ◁ₐ f ≫ₐ (tAssoc ..).hom := by
  rw [← tAssoc_nat, tMap_aid]

private theorem pent :
    (tAssoc R L (Y ⊗ₒ E)).hom ≫ₐ R ◁ₐ (tAssoc ..).inv =
      (tAssoc ..).inv ≫ₐ (tAssoc ..).hom ▷ₐ E ≫ₐ (tAssoc ..).hom := by
  apply (tAssoc ..).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq, ← raₐ% tPentagon, ← wl_seq, IsoA.hom_inv,
    tMap_aid, Mor.seq_aid]

variable (m : Mor (R ⊗ₒ L) A) (n : Mor (R ⊗ₒ L') A')
variable (s : Mor (L ⊗ₒ Y) L') (u : Mor (A ⊗ₒ Y) A')

private theorem natural₂ :
    m ▷ₐ (Y ⊗ₒ E) ≫ₐ (tAssoc ..).inv = (tAssoc ..).inv ≫ₐ (m ▷ₐ Y) ▷ₐ E := by
  rw [← tAssoc_inv_nat, tMap_aid]

private theorem feed (f : Mor E (Y ⊗ₒ E))
    (h : m ▷ₐ Y ≫ₐ u = (tAssoc ..).hom ≫ₐ R ◁ₐ s ≫ₐ n) :
    (tAssoc ..).inv ≫ₐ m ▷ₐ E ≫ₐ Insert.one u f =
      R ◁ₐ Insert.one s f ≫ₐ (tAssoc ..).inv ≫ₐ n ▷ₐ E := by
  apply (tAssoc ..).hom_isIso.cancel_left.mp
  simp only [Insert.one, wl_seq, Mor.seq_assoc]
  rw [IsoA.hom_inv_seq, raₐ% wr_seq_wl, ← raₐ% wl_seq_wr,
    raₐ% natural₂, ← wr_seq, h]
  rw [raₐ% natural, raₐ% pent, raₐ% tAssoc_inv_nat, IsoA.hom_inv_seq,
    wr_seq, wr_seq]

end

variable {I : Type} (M : Machine I) (i : I)

theorem braid_merge (R L A : Tokens) :
    merge M i R L A = (tBraid ..).hom ≫ₐ merge M i L R A := by
  dsimp [merge, Machine.book, Graded.book]
  by_cases h : deg R + deg L = deg A
  · have h' : deg L + deg R = deg A := (add_comm ..).trans h
    rw [dite_eq_left h, dite_eq_left h']
    exact (M.R i).braid h h'
  · have h' : deg L + deg R ≠ deg A := by rwa [add_comm]
    rw [dite_eq_right h, dite_eq_right h', Mor.seq_zero]

def bow (L R A : Tokens) (E : M.N i) :
    Mor ((M.V i L ⊗ₒ E) ⊗ₒ M.V i R) (M.V i A ⊗ₒ E) :=
  (tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ merge M i R L A ▷ₐ E

variable {M i} {s : Station I} {S T : Finset ℕ}

theorem Opens.symm (o : Opens M s S T i) : Opens M s T S i := by
  intro A ca fa
  rw [braid_merge]
  exact (tBraid ..).hom_isIso.seq (o A ca fa)

/-- Tokens split silently. Records also the merge isomorphism in R-L order. -/
structure Piece (M : Machine I) (S T : Finset ℕ) (i : I) (L R A : Tokens) : Prop where
  fst : A.onSlots S = L
  snd : A.onSlots T = R
  cat : CatWords R L A
  iso : (merge M i R L A).IsIso

variable {L L' R A A' : Tokens}

theorem Opens.piece (o : Opens M s S T i) (b : Bisects s S T)
    (v : A ⊆ (s.K i).tokens) (f : A.Fits s.F) :
    Piece M S T i (A.onSlots S) (A.onSlots T) A :=
  ⟨rfl,rfl,⟨disjoint A b.disjoint.symm, b.symm.union f⟩,o.symm A v f⟩

theorem Piece.merge_iso (p : Piece M S T i L R A) : (merge M i L R A).IsIso := by
  rw [braid_merge]; exact (tBraid ..).hom_isIso.seq p.iso

/-- Square: assumes concatenation on the whole side. -/
theorem Piece.square (p : Piece M S T i L R A) (q : Piece M S T i L' R A')
    {Y : I → Tokens} {E : Battery M} (f : StepOp Y E) (c : CatWords A (Y i) A') :
    bow M i L R A (E i) ≫ₐ f.act i A A' =
    f.act i L L' ▷ₐ M.V i R ≫ₐ bow M i L' R A' (E i) := by
  unfold bow StepOp.act
  rw [Mor.seq_assoc, Mor.seq_assoc, raₐ% tBraid_nat]
  rw [feed]
  · have d : deg L + deg (Y i) = deg L' := by
      apply add_left_cancel (a := deg R)
      rw [← add_assoc,p.cat.add,c.add,q.cat.add]
    dsimp [merge, Machine.book, Graded.book]
    rw [dite_eq_left p.cat.add,dite_eq_left c.add,dite_eq_left d,dite_eq_left q.cat.add]
    exact (M.R i).assoc ..

end Slots

open Slots

namespace Holders

variable {I : Type} {M : Machine I} {p : Lamps M} (h : Holders p)
variable {s : Station I} {S T : Finset ℕ} (P Q : h.Panel)

theorem pair_screen (i : I) (A : Tokens) : (h.pair S T P Q).cut i A =
    (h i).c.map (merge M i (A.onSlots S) (A.onSlots T) A)
      ((h i).g.rect (P.cut i (A.onSlots S)) (Q.cut i (A.onSlots T))) := rfl

theorem pair_comm : h.pair S T P Q = h.pair T S Q P := by
  funext i A
  change (h.pair S T P Q).cut _ _ = (h.pair T S Q P).cut _ _
  rw [pair_screen, pair_screen, braid_merge, Palet.map_seq, ((h i).g.braid ..).eq]

theorem pair_moves {i} {L R A} (z : Piece M S T i L R A) :
    (h i).c.Moves ((h i).g.rect (P.cut i L) (Q.cut i R)) (merge M i L R A)
      ((h.pair S T P Q).cut i A) :=
  ⟨z.merge_iso, by rw [pair_screen,z.fst,z.snd]⟩

theorem bow_moves {i} {L R A} (z : Piece M S T i L R A) (E : M.N i) :
    (h i).c.Moves ((h i).g.rect (P.wr i L E) (Q.cut i R)) (bow M i L R A E)
      ((h.pair S T P Q).wr i A E) := by
  rw [pair_comm]
  have c : (h i).c.Moves ((h i).g.rect (Q.cut i R) (P.cut i L))
      (merge M i R L A) ((h.pair T S Q P).cut i A) :=
    ⟨z.iso, by rw [pair_screen,z.snd,z.fst]⟩
  exact ((h i).g.braid ..).seq (((h i).g.assoc_wr ..).inv.seq (c.wr _))

variable {h P Q}

theorem Paired.symm (k : h.Paired s S T) : h.Paired s T S :=
  ⟨k.valid,k.deep,k.sal,k.knobs,k.split.symm,k.opens.mono (fun _ o => o.symm),k.right,k.left⟩

theorem Paired.sal_pair (k : h.Paired s S T) (a : P.Sal s.U) (b : Q.Sal s.U) :
    (h.pair S T P Q).Sal s.U := by
  filter_upwards [k.sal,a,b] with i hi ha hb A
  rw [pair_screen]
  exact (h i).shelf.map _ (hi (ha _) (hb _))

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
