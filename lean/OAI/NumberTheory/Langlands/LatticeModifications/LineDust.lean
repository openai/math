module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Line
public import OAI.NumberTheory.Langlands.TFun.Bridle
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# Tracking the dust tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) (F : TFun K N)

variable {G}

lemma Full.bipWire {X Y : K} {X' Y' : N} {p : Mor (F X) X'} {q : Mor (F Y) Y'}
    (hp : G.Full p) (hq : G.Full q) : G.Full (F.bipWire p q) := by
  have l : G.Leads ⊤ bip.inl (G.map (F.bipWire p q) ⊤) := by
    rw [Leads, ← hp.eq, ← G.map_seq, ← (TFun.Matches.inl F p q).eq, G.map_seq]
    exact G.map_mono _ le_top
  have r : G.Leads ⊤ bip.inr (G.map (F.bipWire p q) ⊤) := by
    rw [Leads, ← hq.eq, ← G.map_seq, ← (TFun.Matches.inr F p q).eq, G.map_seq]
    exact G.map_mono _ le_top
  have h := ((G.leads_top ⊤ bip.fst).seq l).add ((G.leads_top ⊤ bip.snd).seq r)
  rw [bip.total, Leads, G.map_aid] at h
  exact top_unique h

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} {M : s.Press} {S : Shelf}

def Wire.pair (X Y : s.Wire) : s.Wire where
  v := bip X.v Y.v
  a := bip X.a Y.a
  b k := bip (X.b k) (Y.b k)
  p := s.F.bipWire X.p Y.p
  q k := (s.J k).bipWire (X.q k) (Y.q k)

lemma Wire.Full.pair {X Y : s.Wire} (hx : X.Full) (hy : Y.Full) : (X.pair Y).Full :=
  ⟨hx.a.bipWire _ hy.a, (hx.b.and hy.b).mono fun _ h => h.1.bipWire _ h.2⟩

variable {ι : Type} [Fintype ι]

def terms (s : Stove) (X : ι → Badges) (H : Finset Badges) :=
  Wire.bundle (fun i => s.term (X i) H)

def errors (s : Stove) (X : ι → Badges) (k) := ∑ i, s.error (X i) k

lemma Burns.terms (hb : s.Burns S) (hm : s.Sees S M) {X : ι → Badges} {H}
    (hx : ∀ i, Used S (X i)) (hh : H ⊆ S.inventory.powerset) :
    (s.terms X H).Read M (s.errors X) :=
  Wire.Read.bundle (fun i => hb.term hm (hx i) hh)

def left (X : Badges) (G : Finset Badges) (_ : Bits G) : Badges := X

def right (X : Badges) (G : Finset Badges) (e : Pair G) : Badges := X ∪ e.j

def nodes (X : Badges) (j : ι → Badges) (i) := X ∪ j i

def edges (X : Badges) (j : ι → Badges) (e : Edge ι) := X ∪ j e.lo ∪ j e.hi

namespace Burns

variable (hb : s.Burns S)
include hb

lemma emit_tracks {X Y Z} (cat : CatWords X Y Z) (sub : Z ⊆ S.inventory) (H b) :
    (s.term X H).Tracks (s.term Z H)
     (s.m.emit X Z H Y b) (s.g.mill.emit X Z H Y b)
     (fun k => (s.h k).mill.emit X Z H Y b) :=
  ⟨hb.quotient.emit cat sub H b, hb.quotient_actual.mono fun _ q => q.emit cat sub H b⟩

lemma square_tracks {X} {j : ι → Badges} (hs : X ⊆ S.inventory)
    (hj : ∀ i, j i ⊆ S.inventory) (d : ∀ i, Disjoint X (j i))
    (p : Pairwise (Function.onFun Disjoint j)) (H) :
    (s.terms (nodes X j) H).Tracks (s.terms (edges X j) H)
      (s.m.square X H j).d (s.g.mill.square X H j).d
      (fun k => ((s.h k).mill.square X H j).d) :=
  ⟨hb.quotient.square hs hj d p H,
   hb.quotient_actual.mono fun _ q => q.square hs hj d p H⟩

lemma cell_tracks {c : Cell Badge} (h : c.Fits S.inventory) :
    (s.terms (left c.A c.G) c.G).Tracks (s.terms (right c.A c.G) c.G)
      (s.m.cell c).d (s.g.mill.cell c).d (fun k => ((s.h k).mill.cell c).d) :=
  ⟨hb.quotient.problem h c.G,
   hb.quotient_actual.mono fun _ q => q.problem h c.G⟩

lemma stack_tracks {X Y G}
    (h : (Cell.mk X (insert Y G)).Fits S.inventory)
    (d : ∀ y ∈ G, Disjoint Y y) (H) :
    ((s.terms (left (X ∪ Y) G) H).pair (s.terms (right X G) H)).Tracks
      (s.terms (right (X ∪ Y) G) H)
      (s.m.stack X H G Y) (s.g.mill.stack X H G Y)
      (fun k => (s.h k).mill.stack X H G Y) :=
  ⟨hb.quotient.stack h d H,
   hb.quotient_actual.mono fun _ q => q.stack h d H⟩

end Burns

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
