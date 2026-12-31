module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DraftMat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DraftDrawer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Price on a single bunk

A singleton wire, auxiliary a tensor-unit stand-in.
Putting the ticket-loaded root price on the bunk gives
exactly the ticket wire price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {i : I}
variable {p : Lamp (M.bench i)}
variable (P : Chart p) (r : (M.bench i).S.Region)

local notation "one" => tUnit (M.N i)

private theorem unit_post {C : Ac.{0}} [Tensor C] {X Y Z : C}
    (t : Mor X Y) (u : Mor (tUnit C) Z) :
    t ≫ₐ (tLUnit Y).inv ≫ₐ u ▷ₐ Y =
      (tRUnit X).inv ≫ₐ X ◁ₐ u ≫ₐ (tBraid X Z).hom ≫ₐ Z ◁ₐ t := by
  have h : (tRUnit X).inv ≫ₐ (tBraid X (tUnit C)).hom = (tLUnit X).inv := by
    apply (tLUnit X).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,tBraid_tLUnit]
    simp
  rw [← Mor.seq_assoc,tLUnit_inv_nat,Mor.seq_assoc,
    ← Mor.seq_assoc _ (tBraid ..).hom,tBraid_nat,
    Mor.seq_assoc (tBraid ..).hom, ← Mor.seq_assoc (tRUnit _).inv,h]
  rw [← tMap_seq,← tMap_seq]
  simp

private theorem via_cradle (x : Atom (M.N i) Grade)
    (e : deg (word x) = x.g) (u : IsoA one x.aux) :
    M.cradle i _ x e u =
      (tRUnit _).inv ≫ₐ M.V i (word x) ◁ₐ u.hom ≫ₐ M.orient i x := by
  rw [Machine.orient,dite_eq_left e]
  exact unit_post ..

theorem Chart.cradle (x : Atom (M.N i) Grade) (Y : Tokens) (e : deg Y = x.g)
    (u : IsoA one x.aux) (a : p.Good) :
    (p.eval.map (M.cradle i Y x e u)).push (P.signed r Y) =
      P.atom r x := by
  obtain rfl : word x = Y := word_of e
  rw [via_cradle]
  simp only [p.eval.map_seq,Mor.seq_push]
  have t := a.bright.wr_unit (P.signed r (word x))
  have s := a.bright.wr_iso (P.signed r (word x)) u
  nth_rw 1 [← t]
  rw [← Mor.seq_push (p.eval.map (tRUnit _).hom), ← p.eval.map_seq, IsoA.hom_inv, p.eval.map_aid, Mor.aid_push, s]
  rfl

section

variable (M) (i)

/-- Bunk leg from ticket root. -/
def Machine.arrive (r : (M.bench i).S.Region)
    (x : Pkt (M.N i) Grade) (j : x.idx) (Y : Tokens) (e : deg Y = (x.term j).g)
    (u : IsoA one (x.term j).aux) :=
  (ticket M i r Y).map Y ≫ₐ (M.bench i).F.map (M.bunk i x j Y e u)

end

theorem Chart.arrive (a : p.Good)
    (x : Pkt (M.N i) Grade) [Subsingleton x.idx]
    (j : x.idx) (Y : Tokens) (e : deg Y = (x.term j).g)
    (u : IsoA one (x.term j).aux) :
    (p.eye.map (M.arrive i r x j Y e u)).push (rootRate P r Y) =
      P.ticketCut r x := by
  rw [Machine.arrive,p.eye.map_seq,Mor.seq_push,p.eye.map_passive,Machine.bunk,
    p.eval.map_seq,Mor.seq_push]
  change Mor.push _ (Mor.push _ (P.signed r Y)) = _
  rw [P.cradle r _ _ e u a,ticketCut]
  exact le_antisymm (Finset.le_sup
      (f := fun j => (p.eval.map (M.into i x j)).push (P.atom r (x.term j))) (Finset.mem_univ j))
    (Finset.sup_le fun k _ => by obtain rfl : j = k := Subsingleton.elim ..; exact le_rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
