module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Batch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bus
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.AFExact

/-!
# Building booths from atomic observations

A mosaic is a panel filled by atomic observations, with testing
arrows which are literal on seed evaluation. Each such mosaic gives
a booth (using batches). We check booth conditions and coverage.

Also a simultaneous insertion criterion (Drop hull).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

abbrev Hall.bus (x : Hall S) (i : x.ix) : Bus x.toBase x.real (x.wire i) (x.view i) :=
  (x.atom i).compare

/-- Seed positivity with one droppability witness for each battery common to all atoms. -/
structure Hall.Adapted (x : Hall S) : Prop where
  scale : x.real.Scales 1
  pos (i a) : (x.atom i).Pos (x.w a)
  drops (B : S) (hb : len S B = 1) :
    ∃ d, ∀ i, Bus.Drops (x.bus i) B hb d

variable {x : Hall.{u} S}

theorem Hall.Adapted.good (h : x.Adapted) : x.Good where
  scale := h.scale
  atom i := {
    pos := h.pos i
    insert := by
      intro B a hb U
      obtain ⟨d,hd⟩ := h.drops B hb
      exact Bus.Drops.insert (c := x.bus i) (hd i) h.scale.exact U
  }

theorem Hall.Adapted.batch (h : x.Adapted) : x.batch.Adapted where
  scale := h.scale
  pos i a := by
    cases i with
    | unit i => exact h.pos i a
    | sum f => exact Atom.Pos.sum fun i => h.pos (f i) a
  drops B hb := by
    obtain ⟨d,hd⟩ := h.drops B hb
    refine ⟨d, fun i => ?_⟩
    cases i with
    | unit i => exact hd i
    | sum f => exact Bus.drops_sum (fun i => x.bus (f i)) fun i => hd (f i)

variable {ι : Type} {d : ι → ℕ}

/-- A panel of atoms with chosen arrows in both layers. -/
structure Mosaic (x : Hall S) (p : Panel d) where
  tile : p.Point → x.ix
  edge (t : p.Test) (k : ℕ) (v : t.Layer (k+1)) (u : t.Layer k) :
    AT (x.view (tile (t.pt u))) (x.view (tile (t.pt v)))
  printArrow (t : p.Test) (k : ℕ) (v : t.Layer (k+1)) (u : t.Layer k) :
    Mor (x.wire (tile (t.pt u))) (x.wire (tile (t.pt v)))

variable {p : Panel d}

namespace Mosaic

variable (m : Mosaic x p)

abbrev raster : Raster p x.cat x.coeff := ⟨x.view ∘ m.tile,m.edge⟩

def Passes : Prop := ∀ (t : p.Test) k v u, Bus.Edge (x.bus (m.tile (t.pt u))) (x.bus (m.tile (t.pt v)))
  (m.printArrow t k v u) (m.edge t k v u)

variable [Finite ι] (b : Budget) (P : Price x.cat)

abbrev booth : Booth x.batch where
  shape := p.format b
  idx l := Batch.sum fun i => m.tile (Panel.entry b l i)
  price := P
  edge t k := bipro.matrix (m.printArrow t k)
  move := (m.raster.screen b).edge

theorem good (hx : x.Adapted) (hp : m.Passes) (hg : (m.raster.screen b).Projects P) :
    (m.booth b P).Good := by
  refine Booth.good _ hx.batch.good hg ?_
  intro a t k
  change p.Test at t
  exact Bus.edge_sum (fun u => x.bus (m.tile (t.pt u))) (fun v => x.bus (m.tile (t.pt v)))
    (m.printArrow t k) (m.edge t k) (hp t k) a

end Mosaic

/-- Simple spanning data for a single observation. -/
structure SplitAt (x : Hall S) (P : Price x.cat) (i : x.ix) where
  g : Booth x.batch
  good : g.Good
  cost : g.price = P
  label : g.Label
  proj : AT (x.view i) (x.batch.view (g.idx label))
  incl : AT (x.batch.view (g.idx label)) (x.view i)
  split (z) : proj.app z ≫ₐ incl.app z = aid _

namespace Mosaic

variable [Finite ι]

theorem split {m : Mosaic x p} {b : Budget} {P : Price x.cat}
    {i : x.ix} (s : p.Point) (good : (m.booth b P).Good)
    (α : AI (x.view i) (x.view (m.tile s))) :
    Nonempty (SplitAt x P i) := by
  let v : Unit → _ := fun _ => x.view (m.tile s)
  refine ⟨⟨_, good, rfl, Panel.Label.atom s,
    α.hom.seq (afSum.incl v ()), (afSum.proj v ()).seq α.inv, fun z => ?_⟩⟩
  change ((α.app z).hom ≫ₐ bipro.incl (fun j => v j z) ()) ≫ₐ
    bipro.proj (fun j => v j z) () ≫ₐ (α.app z).inv = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc _ _ (α.app z).inv, bipro.incl_proj, Mor.aid_seq, IsoA.hom_inv]

end Mosaic

theorem splits_batch {P : Price x.cat} (b : Batch x)
    (h : ∀ j, Nonempty (SplitAt x P (b.term j))) :
    Nonempty (Spans (x := x.batch) P b) := by
  cases b with
  | unit i =>
    obtain ⟨d⟩ : Nonempty (SplitAt x P i) := h ()
    refine ⟨{ J := Unit
              booth := fun _ => d.g
              label := fun _ => d.label
              good := fun _ => d.good
              cost := fun _ => d.cost
              proj := fun _ => d.proj
              incl := fun _ => d.incl
              total := ?_ }⟩
    intro z
    rw [Fintype.sum_unique]
    exact d.split z
  | @sum I _ f =>
    let v := fun j => x.view (f j)
    let d (j : I) : SplitAt x P (f j) := (h j).some
    let := Fintype.ofFinite I
    refine ⟨{ J := I
              booth := fun j => (d j).g
              label := fun j => (d j).label
              good := fun j => (d j).good
              cost := fun j => (d j).cost
              proj := fun j => (afSum.proj v j).seq (d j).proj
              incl := fun j => (d j).incl.seq (afSum.incl v j)
              total := ?_ }⟩
    intro z
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (bipro.total (fun j => v j z))
    rw [AT.seq_app, AT.seq_app, Mor.seq_assoc,
      ← Mor.seq_assoc _ ((d j).incl.app z), (d j).split, Mor.aid_seq]
    rfl

theorem Hall.covers
    (split : ∀ s : Finset x.ix, ∃ P : Price x.cat, ∀ i ∈ s, Nonempty (SplitAt x P i)) :
    x.batch.Covers := by
  classical
  intro s
  let fam (b : Batch x) := (Set.finite_range b.term).toFinset
  obtain ⟨P,h⟩ := split (s.biUnion fam)
  refine ⟨P, fun b hb => splits_batch b fun j => h _ ?_⟩
  exact Finset.mem_biUnion.mpr ⟨b,hb,(Set.Finite.mem_toFinset _).mpr ⟨j,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
