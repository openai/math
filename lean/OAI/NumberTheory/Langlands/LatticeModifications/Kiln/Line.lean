module

public import OAI.NumberTheory.Langlands.LatticeModifications.WireSum
public import OAI.NumberTheory.Langlands.LatticeModifications.WireRight

/-!
# Ordinary words in a stove
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

lemma Used.sub {S : Shelf} {X} (h : Used S X) : X ⊆ S.inventory := by
  rcases h with ⟨_,h⟩ | h
  · exact h.sub
  · exact h.sub

namespace Stove

variable (s : Stove)

def line (X : Badges) : s.Wire where
  v := s.m.b.v X
  a := s.g.book.v X
  b k := (s.h k).book.v X
  p := s.g.π X
  q k := (s.h k).π X

def term (X : Badges) (H : Finset Badges) := (s.line X).wr (s.m.car H)

namespace Wire

variable {s}

structure Read (X : s.Wire) (M : s.Press) (e : s.ι → ℝ) : Prop where
  full : X.Full
  shows : X.Shows M e

variable {M : s.Press}

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
lemma Read.rank {X : s.Wire} (h : X.Read M e) :
    Close s.V e (fun k => (s.c k).rank (X.b k)) (fun _ => s.G.rank X.a) :=
  h.shows.rank h.full

lemma Read.wr {e : s.ι → ℝ} {X : s.Wire} (h : X.Read M e) {Y} (hy : ∀ k, (s.c k).rank (s.J k Y) = 1) :
    (X.wr Y).Read M e :=
  ⟨h.full.wr _, h.shows.wr (.of_forall hy)⟩

lemma Read.bundle {ι : Type} [Fintype ι] {X : ι → s.Wire} {e : ι → s.ι → ℝ}
    (h : ∀ i, (X i).Read M (e i)) : (bundle X).Read M (fun k => ∑ i, e i k) :=
  ⟨.bundle (fun i => (h i).full), .bundle (fun i => (h i).shows)⟩

end Wire

variable {s} {M : s.Press} {S : Shelf}

lemma Burns.full (hb : s.Burns S) {X} (hx : X ⊆ S.inventory) :
    (s.line X).Full :=
  ⟨s.G.full_split _ _ (hb.quotient.split hx),
   hb.quotient_actual.mono fun k q => (s.c k).full_split _ _ (q.split hx)⟩

lemma Burns.line_of (hb : s.Burns S) {X} (hx : X ⊆ S.inventory)
    (h : M.View _ (s.ker X) (s.view X)) : (s.line X).Read M (s.error X) :=
  ⟨hb.full hx, _, h, .of_forall fun _ => le_rfl⟩

lemma Burns.line (hb : s.Burns S) (hm : s.Sees S M) {X} (hx : Used S X) :
    (s.line X).Read M (s.error X) :=
  hb.line_of hx.sub (hm hx)

lemma Burns.term (hb : s.Burns S) (hm : s.Sees S M) {X H}
    (hx : Used S X) (hh : H ⊆ S.inventory.powerset) :
    (s.term X H).Read M (s.error X) :=
  (hb.line hm hx).wr (fun k => hb.light_actual k H hh)

end Stove

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
