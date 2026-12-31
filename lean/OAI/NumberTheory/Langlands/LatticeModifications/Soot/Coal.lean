module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.IndoorGate
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Conveyor

/-!
# Indoor estimates for replacement dust

Just as `Kiln.Stove.Burns` for the original grain issue. The ordinary
quotient press is insensitive to the change of grains. Thus for a clean
replacement we have the same cell and stack indoor comparisons as for
the original grains, and we still have the same gate recipe.

We reuse the Kiln estimates on wires. A few applications (since
`Burns` wouldn't hold after replacement) and the gate recipe are
adapted here.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply
open Kiln Vacuum Filter Needle Strings Stove

variable {s : Stove} (r : Repair s.g) {S : Shelf} {d : Badges → ℕ+}

public abbrev send (k) := (r.serve (s.h k)).mill

/-- Actual receiver conditions for the replacement. -/
public structure Fired (S : Shelf) (d : Badges → ℕ+) (k : s.ι) : Prop where
  solid : Solid (s.A k) (s.h k).book S (send r k)
  ready {j} : j ∈ S.inventory.powerset →
    Strings.Ready (d j) (s.c k).rank ((send r k).duo {j} j)

/-- Indoor conditions. -/
public structure Live (S : Shelf) (d : Badges → ℕ+) : Prop where
  burns : s.Burns S
  valid : r.weave.Valid S.inventory
  slack : HasSlack r.weave s.G.counter S.inventory
  actor : r.mill.Light s.G.rank S.inventory
  ready {j} : j ∈ S.inventory.powerset →
    Strings.Ready (d j) s.G.rank (r.mill.duo {j} j)
  light (k) : (send r k).Light (s.c k).rank S.inventory
  fired : ∀ᶠ k in s.V.f, Fired r S d k

variable {r}

lemma serve {K N : Ac.{0}} [Tensor K] [Tensor N] {m : Mill K Badge} {G : TFun K N}
    (x : Swap m) {g : Chart m G} {F} (q : g.Quotient F) : (x.serve g).Quotient F :=
  ⟨fun u => q.split u, q.empty, fun c => q.mul c⟩

public theorem Clean.live [ChartKit] {ρ} (h : Clean ρ s.G.counter S.inventory d r)
    (b : s.Burns S) (l : Respected s ρ) : Live r S d := by
  have L k : (send r k).Light (s.c k).rank S.inventory :=
    fun _ u => (l.actual k _).trans (h.light _ u)
  refine ⟨b, h.actor, h.slack, fun _ u => (l.rank _).trans (h.light _ u), ?_, L, ?_⟩
  · exact fun u => (h.ready u).zoom s.F.toSTFun l.rank (s.g.π _) _
      (b.quotient.split (Finset.mem_powerset.mp u))
  filter_upwards [b.quotient_actual] with k q
  exact ⟨⟨rfl, b.onGear k, (ChartKit.law _ _).mill h.valid (serve _ q), L k⟩,
    fun u => (h.ready u).zoom _ (l.actual k) ((s.h k).π _) _
      (q.split (Finset.mem_powerset.mp u))⟩

namespace Live

def one (r : Repair s.g) (A H) := (s.line A).wr (r.issue.car H)

def words {ι : Type} [Fintype ι] (r : Repair s.g) (A : ι → Badges) (H) :=
  Wire.bundle (fun i => one r (A i) H)

variable (b : Live r S d) {c : Cell Badge} {M : s.Press}
include b

lemma read (hm : s.Sees S M) {A H} (x : Used S A) (j : H ⊆ S.inventory.powerset) :
    (one r A H).Read M (s.error A) :=
  (b.burns.line hm x).wr fun k => b.light k _ j

lemma reads {ι : Type} [Fintype ι] (hm : s.Sees S M) {A : ι → Badges} {H}
    (x : ∀ i, Used S (A i)) (j : H ⊆ S.inventory.powerset) :
    (words r A H).Read M (s.errors A) :=
  .bundle fun i => b.read hm (x i) j

public theorem emit {X Y H} (hx : Used S X) (hh : H ⊆ S.inventory.powerset)
    (hz : Used S (X ∪ Y)) (disj : Disjoint X Y) :
    Under s.V (fun k => s.error X k + s.error (X ∪ Y) k)
      (fun _ => s.G.counter.loss (r.mill.emit X (X ∪ Y) H Y false))
      (fun k => (s.c k).counter.loss ((send r k).emit X (X ∪ Y) H Y false)) := by
  have cat : CatWords X Y (X ∪ Y) := ⟨disj, rfl⟩
  have e : (one r X H).Tracks (one r (X ∪ Y) H)
      (r.issue.emit X _ H Y false) (r.mill.emit X _ H Y false)
      (fun k => (send r k).emit X _ H Y false) :=
    ⟨(serve _ b.burns.quotient).emit cat hz.sub H false,
     b.burns.quotient_actual.mono fun _ q => (serve _ q).emit cat hz.sub H false⟩
  obtain ⟨M, hm⟩ := b.burns.press
  exact e.loss (b.read hm hx hh).full (b.read hm hx hh).shows (b.read hm hz hh).shows

lemma track (h : c.Fits S.inventory) :
    (words r (left c.A c.G) c.G).Tracks (words r (right c.A c.G) c.G)
      (r.issue.cell c).d (r.mill.cell c).d (fun k => ((send r k).cell c).d) :=
  ⟨(serve _ b.burns.quotient).problem h c.G,
   b.burns.quotient_actual.mono fun _ q => (serve _ q).problem h c.G⟩

public theorem cell (h : c.Fits S.inventory)
    (base : Used S c.A) (each : ∀ j ∈ c.G, Used S (c.A ∪ j)) :
    Under s.V (s.errors (right c.A c.G))
      (fun k => (s.c k).counter.cost ((send r k).cell c).d)
      (fun _ => s.G.counter.cost (r.mill.cell c).d) := by
  obtain ⟨M, hm⟩ := b.burns.press
  exact (b.track h).cost
    (b.reads hm (A := left c.A c.G) (fun _ => base) h.grains).full
    (b.reads hm (A := right c.A c.G) (fun e => each _ e.mates.mem) h.grains).shows

public theorem stack {X Y G H}
    (h : (Cell.mk X (insert Y G)).Fits S.inventory)
    (apart : ∀ j ∈ G, Disjoint Y j) (sub : H ⊆ S.inventory.powerset)
    (xy : Used S (X ∪ Y)) (before : ∀ j ∈ G, Used S (X ∪ j))
    (after : ∀ j ∈ G, Used S (X ∪ Y ∪ j)) :
    Under s.V (s.errors (right (X ∪ Y) G))
      (fun k => (s.c k).counter.cost ((send r k).stack X H G Y))
      (fun _ => s.G.counter.cost (r.mill.stack X H G Y)) := by
  have e : ((words r (left (X ∪ Y) G) H).pair (words r (right X G) H)).Tracks
      (words r (right (X ∪ Y) G) H)
      (r.issue.stack X H G Y) (r.mill.stack X H G Y)
      (fun k => (send r k).stack X H G Y) :=
    ⟨(serve _ b.burns.quotient).stack h apart H,
     b.burns.quotient_actual.mono fun _ q => (serve _ q).stack h apart H⟩
  obtain ⟨M, hm⟩ := b.burns.press
  exact e.cost
    ((b.reads hm (A := left (X ∪ Y) G) (fun _ => xy) sub).full.pair
      (b.reads hm (A := right X G) (fun e => before _ e.mates.mem) sub).full)
    (b.reads hm (A := right (X ∪ Y) G) (fun e => after _ e.mates.mem) sub).shows

lemma charge (hm : s.Sees S M)
    (h : c.Fits S.inventory)
    (base : Used S c.A) (each : ∀ j ∈ c.G, Used S (c.A ∪ j)) {A B}
    (run : (one r c.A c.G).Runs M A B) :
    Under s.V (s.errors (right c.A c.G))
      (fun k => bill (s.c k) (send r k) c (B k)) (fun _ => bill s.G r.mill c A) := by
  let X := one r c.A c.G
  let v := Bits.top c.G
  have e : (words r (left c.A c.G) c.G).Tracks X
      (tip r.issue c) (tip r.mill c) (fun k => tip (send r k) c) :=
    ⟨(Insert.groupMap_proj s.F (fun _ => X.p) v).symm,
      .of_forall fun k => (Insert.groupMap_proj (s.J k) (fun _ => X.q k) v).symm⟩
  exact (b.track h).slack e
    (b.reads hm (A := left c.A c.G) (fun _ => base) h.grains).full
    (b.reads hm (A := right c.A c.G) (fun e => each _ e.mates.mem) h.grains).shows run

end Live

variable [SemiRotorKit.{0, 0}]
variable {P : Curve} {c : Cell Badge} {X : Badges} {w : Tuning}
  {a u δ v e t q : ℝ}

lemma glazed_waste {A : Mirror.Gear} {m : Mill A.N Badge}
    (frost : Slabs A.g (fun h => Glazed A m P c X a w u h δ v e t))
    (ha : A.On) (hc : A.c.rank (m.car c.G) = 1)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hq : 0 ≤ q) (hq' : q < 1)
    {L : A.c.Cut (m.term c.A c.G)}
    (hs : bill A.c m c L ≤ (cold P c.G a w - δ + q*t)*u) :
    A.c.waste (m.b.mul X c.A (X ∪ c.A)) L ≤
      e*v + q*A.c.rank (m.b.v (X ∪ c.A)) := by
  obtain ⟨n, h, h₀, h₁, H, _, ice, pass⟩ := frost
  have grid : A.g.Grid n h := ⟨h₀, h₁⟩
  dsimp only [Chilled] at ice
  rw [mul_assoc] at ice
  apply pays_waste ha hc
  apply grid.pays hc hq hq'
  apply pass _ hc _ (A.g.slab_slim ..)
  rw [← top_sup_eq (A.g.slab h (grid.atTime q) L ⊔ A.c.wr H _), ← A.c.gap_join, mul_assoc]
  apply grid.latch (full_tip ..) ice hq hq' (mul_nonneg hu ht)
  exact hs.trans (by ring_nf; exact le_rfl)

public abbrev debit (r : Repair s.g) (c) :=
  s.G.rank (r.mill.cell c).col - s.G.rank (r.weave.v c)

public theorem Live.gate [Mirror.MirrorKit] [RotorKit.{0, 0}] (b : Live r S d)
    (h : c.Fits S.inventory)
    (base : Used S c.A) (each : ∀ j ∈ c.G, Used S (c.A ∪ j))
    (hx : Used S X) (hz : Used S (X ∪ c.A)) (disj : Disjoint X c.A)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hq : 0 ≤ q) (hq' : q < 1)
    {z} (lt : z < (cold P c.G a w - δ + q*t)*u)
    (mild : s.Mild X e v) (quiet : s.Quiet (X ∪ c.A) e v q)
    (room : ∀ᶠ k in s.V.f, debit r c + s.errors (right c.A c.G) k ≤ z)
    (frost : ∀ᶠ k in s.V.f, Slabs (s.A k).g
      (fun h => Glazed (s.A k) (send r k) P c X a w u h δ v e t)) :
    ∀ x : Spigot (r.weave.v c), x.Rotor s.G.rank → s.G.counter.loss (r.weave.gate X c x) ≤ 4*e*v := by
  intro x rot
  apply (gate_loss _ _ b.burns.market X c rot).trans
  obtain ⟨M, hm⟩ := b.burns.press
  obtain ⟨B, run⟩ := (one r c.A c.G).runs M (A := kept s.G r.weave c)
    (s.D.map _ (s.D.top _))
  apply quiet.guide (b.burns.mul_waste hm ⟨disj, rfl⟩ hx base hz
    (run.shines (b.actor _ h.grains) (fun k => b.light k _ h.grains))) mild
  have keptBound : bill s.G r.mill c (kept s.G r.weave c) ≤ debit r c :=
    kept_bill _ _ b.valid.toCycles h
  have price := (b.charge hm h base each run).eventually
    (room.mono fun _ paid => (add_le_add keptBound le_rfl).trans paid) lt
  filter_upwards [frost, price] with k fk pk
  exact glazed_waste fk (b.burns.onGear k) (b.light k _ h.grains) hu ht hq hq' pk

end
end OAI.NumberTheory.Langlands.LatticeModifications.Soot
