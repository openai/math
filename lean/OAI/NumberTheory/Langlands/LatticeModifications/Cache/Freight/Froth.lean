module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Muzzle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral

/-! Slot eligibility evidence, light recorded along a road. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Tube Cuisine Tide

structure Froth (s : PIT.Station I) (x : Qty) (m : I → Marker) (p : Batch M.N) : Prop where
  swell : ∃ y c, Swell M s x p y m c

abbrev Skims (s : PIT.Station I) (L : Lamps M) (x : Qty) {u u' : Batch M.N}
    (k : Road u u') (p q : Batch M.N) :=
  k.All fun f => Buoyant s L x ((f.wr p).wr q)

variable {s t : PIT.Station I} {L : Lamps M} {A B : Finset ℕ} {x : Qty}
variable {p q : Batch M.N} {m : I → Marker}

theorem Froth.boats (h : Froth t x m p) (pad : 0 ≤ t.pad)
    (e : Muzzle t (s.onSlots A)) : Boats s A x p :=
  let ⟨_,_,k⟩ := h.swell
  e.swarm (k.swarm pad)

theorem Muzzle.buoyant (e : Muzzle t s) {f : Tape M p q}
    (h : Buoyant t L x f) : Buoyant s L x f :=
  ⟨e.swarm h.left,e.swarm h.right,e.neutral h.neutral,e.hardy h.hardy⟩

theorem Buoyant.edge [Serre.Available.{0}] (b : Basin s L A B)
    {f : Tape M p q} (e : Muzzle t (s.onSlots A)) (h : Buoyant t L x f) :
    (b.lane x).Edge L f := by
  have w := e.buoyant h
  have v := b.left.peeler.cal.choose_spec
  exact ⟨w.left,w.right,(Tape.neutral_iff_meal b.bright (v.hasRoom w.left)
    (v.hasRoom w.right) f).mp w.neutral,w.hardy⟩

variable {v : PIT.Station I} {n o : I → Marker} {y : Qty}

theorem Froth.join {g : s.Fork t v} (sync : g.Sync m n o) (d : Bool)
    (h : Froth s x m p) (k : Froth t y n q) :
    Froth v (x+y) o (joint d p q) :=
  let ⟨_,_,a⟩ := h.swell
  let ⟨_,_,b⟩ := k.swell
  ⟨_,_,sync.joint_swell d a b⟩

theorem Flight.froth {D : Type} [AddCommGroup D] {a} {p q : Sheet M.N D}
    (h : Flight s a p q) :
    Froth s (p.tag.width + q.tag.width) a.mark (stack a.batch p.box q.box) :=
  ⟨_,_,h.swell⟩

