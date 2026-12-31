module

public import OAI.NumberTheory.Langlands.LatticeModifications.LineDust

/-!
# Indoor dust prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} {M : s.Press} {S : Shelf}

namespace Burns

variable (hb : s.Burns S)
include hb

lemma rank {X} (hx : Used S X) :
    Close s.V (s.error X)
      (fun k => (s.c k).rank ((s.h k).book.v X))
      (fun _ => s.G.rank (s.g.book.v X)) := by
  obtain ⟨M,hm⟩ := hb.press
  exact (hb.line hm hx).rank

lemma emit {X Y} (hx : Used S X) (hy : Y ⊆ S.inventory) (hz : Used S (X ∪ Y))
    (disj : Disjoint X Y) :
    Under s.V (fun k => s.error X k + s.error (X ∪ Y) k)
      (fun _ => s.G.counter.loss (s.g.mill.emit X (X ∪ Y) {Y} Y false))
      (fun k => (s.c k).counter.loss ((s.h k).mill.emit X (X ∪ Y) {Y} Y false)) := by
  obtain ⟨M,hm⟩ := hb.press
  have hy' : ({Y} : Finset Badges) ⊆ S.inventory.powerset :=
    Finset.singleton_subset_iff.mpr (Finset.mem_powerset.mpr hy)
  exact (hb.emit_tracks ⟨disj,rfl⟩ hz.sub {Y} false).loss
    (hb.term hm hx hy').full (hb.term hm hx hy').shows (hb.term hm hz hy').shows

lemma square {n i} {X} {j : Fin n → Badges} {H}
    (sq : S.Square i X j) (sub : H ⊆ S.inventory.powerset)
    (a : ∀ l, Used S (nodes X j l)) (b : ∀ e, Used S (edges X j e)) :
    Under s.V (fun k => s.errors (nodes X j) k + s.errors (edges X j) k)
      (fun _ => (s.g.mill.square X H j).null s.G.counter)
      (fun k => ((s.h k).mill.square X H j).null (s.c k).counter) := by
  obtain ⟨M,hm⟩ := hb.press
  exact (hb.square_tracks sq.ctx.sub (fun l => (sq.each l).sub) sq.disj sq.pairs H).loss
    (hb.terms hm a sub).full (hb.terms hm a sub).shows (hb.terms hm b sub).shows

lemma cell {c : Cell Badge} (h : c.Fits S.inventory)
    (base : Used S c.A) (each : ∀ j ∈ c.G, Used S (c.A ∪ j)) :
    Under s.V (s.errors (right c.A c.G))
      (fun k => (s.c k).counter.cost ((s.h k).mill.cell c).d)
      (fun _ => s.G.counter.cost (s.g.mill.cell c).d) := by
  obtain ⟨M,hm⟩ := hb.press
  exact (hb.cell_tracks h).cost
    (hb.terms hm (X := left c.A c.G) (fun _ => base) h.grains).full
    (hb.terms hm (X := right c.A c.G) (fun e => each _ e.mates.mem) h.grains).shows

lemma stack {X Y G H}
    (h : (Cell.mk X (insert Y G)).Fits S.inventory)
    (d : ∀ j ∈ G, Disjoint Y j) (sub : H ⊆ S.inventory.powerset)
    (xy : Used S (X ∪ Y)) (before : ∀ j ∈ G, Used S (X ∪ j))
    (after : ∀ j ∈ G, Used S (X ∪ Y ∪ j)) :
    Under s.V (s.errors (right (X ∪ Y) G))
      (fun k => (s.c k).counter.cost ((s.h k).mill.stack X H G Y))
      (fun _ => s.G.counter.cost (s.g.mill.stack X H G Y)) := by
  obtain ⟨M,hm⟩ := hb.press
  exact (hb.stack_tracks h d H).cost
    ((hb.terms hm (X := left (X ∪ Y) G) (fun _ => xy) sub).full.pair
      (hb.terms hm (X := right X G) (fun e => before _ e.mates.mem) sub).full)
    (hb.terms hm (X := right (X ∪ Y) G) (fun e => after _ e.mates.mem) sub).shows

end Burns

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
