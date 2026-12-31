module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Cool
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.TwineBeats

/-!
# Ambient twisted carriers

Given any twisted enquiry, draw ambient twists of the same bracketing,
with heated atoms projected to the first summand of their dyads.
Laced to the actor and to every valid window. The resulting actor twist
is beaten by the incoming enquiry, by ringing and board comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Fire Cube Mirror
open scoped Ac
open Dust

namespace Stove
variable {s : Stove} {S : Shelf}

section

variable {N : Ac.{0}} [Tensor N] (b : Book N Badge)

def validCoil (r : N → ℝ) (W : Badges → Prop) : b.Authorization :=
  fun B z => Fire.Open r z ∧ W B

end

/-- Existence of the ambient twist (ambient spigot suffices,
no twisting condition), splicing to beaten actor spigot,
splicing to actual twists. -/
def Coil (S : Shelf) (W : Badges → Prop) (m : ℕ) (A : Badges) (x : Spigot (s.g.book.v A)) :=
  ∃ z : Spigot (s.m.b.v A),
    (∀ k, (s.c k).rank (s.J k z.carrier) = 1) ∧
    (∃ y, Splice s.F (s.g.π A) z y ∧ s.G.Beats x y) ∧
    ∀ k, (s.h k).Quotient S.inventory →
      ∃ y, Splice (s.J k) ((s.h k).π A) z y ∧
        (s.h k).book.Twisted (validCoil _ (s.c k).rank W) m A y

variable {W : Badges → Prop} {A B C : Badges} {x : Spigot (s.g.book.v A)}

lemma Burns.coil_atom (b : s.Burns S) (r : Rings s.G)
    (h : validCoil s.g.book s.G.rank W A x)
    (u : A ⊆ S.inventory) : Coil S W 1 A x := by
  have t : {A} ⊆ S.inventory.powerset := Finset.singleton_subset_iff.mpr
    (Finset.mem_powerset.mpr u)
  have hot := b.heated _ t A (Finset.mem_singleton_self A)
  have fst : ∃ g, g ≫ₐ (bip.fst : Mor (bip (s.m.b.v A) (s.m.b.v A)) _) = aid _ :=
    ⟨bip.inl, bip.inl_fst ..⟩
  obtain ⟨y,⟨_,v,_,_,hv,rfl⟩,s⟩ := splice_open s.F (s.g.π A) _ _
    ⟨_,b.quotient.split u⟩ fst hot (b.light _ t)
  refine ⟨_, ?_, ⟨_,s,r h.1 hv.rank⟩,fun k Q => ?_⟩
  · exact fun k => b.light_actual k _ t
  obtain ⟨w,v,j⟩ := splice_open _ _ _ _ ⟨_,Q.split u⟩ fst hot (b.light_actual k _ t)
  exact ⟨w,j,.atom ⟨v,h.2⟩⟩

lemma Coil.pair (b : s.Burns S)
    {m n} {y : Spigot (s.g.book.v B)}
    (e : CatWords A B C) (h : Coil S W m A x) (g : Coil S W n B y)
    (u : C ⊆ S.inventory) :
    Coil S W (m+n) C (Spigot.twine (s.g.book.mul A B C) x y) := by
  obtain ⟨X,xr,⟨_,xs,xb⟩,xw⟩ := h
  obtain ⟨Y,yr,⟨_,ys,yb⟩,yw⟩ := g
  refine ⟨_, ?_, ⟨_, xs.twine ys (b.quotient.mul_link e u), xb.twine _ yb⟩,fun k Q => ?_⟩
  · intro k
    change (s.c k).rank (s.J k (X.carrier ⊗ₒ Y.carrier)) = _
    rw [(s.c k).isRank.iso ((s.J k).mul ..).symm, (s.c k).isRank.tensor, xr, yr, mul_one]
  obtain ⟨_,p,i⟩ := xw k Q
  obtain ⟨_,q,j⟩ := yw k Q
  exact ⟨_,p.twine q (Q.mul_link e u),.pair e i j⟩

lemma Burns.coil {m} (b : s.Burns S) (r : Rings s.G)
    (h : s.g.book.Twisted (validCoil _ s.G.rank W) m A x)
    (u : A ⊆ S.inventory) : Coil S W m A x := by
  induction h with
  | atom h => exact b.coil_atom r h u
  | pair e _ _ i j => exact .pair b e (i (e.left.trans u)) (j (e.right.trans u)) u

end Stove
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
