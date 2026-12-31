module

public import OAI.NumberTheory.Langlands.LatticeModifications.LineDust
public import OAI.NumberTheory.Langlands.LatticeModifications.WireLatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Indoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Retain
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Quotient.GoldChart

/-!
# Indoor gate insertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} {M : s.Press} {S : Shelf}
variable {c : Cell Badge}

def debt (s : Stove) (c : Cell Badge) :=
  s.G.rank (s.g.mill.cell c).col - s.G.rank (s.g.weave.v c)

lemma tip_tracks (s : Stove) (c : Cell Badge) :
    (s.terms (left c.A c.G) c.G).Tracks (s.term c.A c.G)
      (tip s.m c) (tip s.g.mill c) (fun k => tip (s.h k).mill c) := by
  let X := s.term c.A c.G
  let v := Bits.top c.G
  exact ⟨(Insert.groupMap_proj s.F (fun _ => X.p) v).symm,
    .of_forall fun k => (Insert.groupMap_proj (s.J k) (fun _ => X.q k) v).symm⟩

lemma Burns.bill_bound (hb : s.Burns S) (hm : s.Sees S M)
    (h : c.Fits S.inventory)
    (base : Used S c.A) (each : ∀ j ∈ c.G, Used S (c.A ∪ j)) {A B}
    (run : (s.term c.A c.G).Runs M A B) :
    Under s.V (s.errors (right c.A c.G))
      (fun k => bill (s.c k) (s.h k).mill c (B k)) (fun _ => bill s.G s.g.mill c A) :=
  (hb.cell_tracks h).slack (s.tip_tracks c)
    (hb.terms hm (X := left c.A c.G) (fun _ => base) h.grains).full
    (hb.terms hm (X := right c.A c.G) (fun e => each _ e.mates.mem) h.grains).shows run

lemma Burns.gold [ChartKit] [SemiRotorKit.{0,0}] (hb : s.Burns S) :
    ∀ᶠ k in s.V.f, (s.h k).mill.Gold (s.A k) S.inventory :=
  hb.quotient_actual.mono fun k q =>
    q.gold (hb.onGear k) hb.valid hb.heated (hb.light_actual k)

lemma Burns.gate [Mirror.MirrorKit] [SemiRotorKit.{0,0}] [RotorKit.{0,0}] [ChartKit]
    (hb : s.Burns S)
    (h : c.Fits S.inventory)
    (base : Used S c.A) (each : ∀ j ∈ c.G, Used S (c.A ∪ j))
    {X} (hx : Used S X) (hz : Used S (X ∪ c.A)) (disj : Disjoint X c.A)
    {P : Curve} {a g u v δ q t e z : ℝ}
    (hu : 0 ≤ u) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 0 ≤ t) (hq : 0 ≤ q) (hq' : q < 1)
    (lt : z < (yieldRate c.G δ (iceScore P c.G a g) + q*t)*u)
    (mild : s.Mild X e v) (quiet : s.Quiet (X ∪ c.A) e v q)
    (room : ∀ᶠ k in s.V.f, s.debt c + s.errors (right c.A c.G) k ≤ z)
    (frost : ∀ᶠ k in s.V.f, Slabs (s.A k).g
      (fun h => Frost (s.A k).g (s.h k).book P c X a g u h δ v e t)) :
    ∀ x : Spigot (s.g.weave.v c), x.Rotor s.G.rank → s.G.counter.loss (s.g.weave.gate X c x) ≤ 4*e*v := by
  intro x rot
  apply (gate_loss _ _ hb.market X c rot).trans
  obtain ⟨M,hm⟩ := hb.press
  obtain ⟨B,run⟩ := (s.term c.A c.G).runs M (A := kept s.G s.g.weave c)
    (s.D.map _ (s.D.top _))
  apply quiet.guide (hb.mul_waste hm ⟨disj,rfl⟩ hx base hz
    (run.shines (hb.light _ h.grains) (fun k => hb.light_actual k _ h.grains))) mild
  have keptBound : bill s.G s.g.mill c (kept s.G s.g.weave c) ≤ s.debt c :=
    kept_bill _ _ hb.signed.toCycles h
  have price := (hb.bill_bound hm h base each run).eventually
    (room.mono fun _ w => (add_le_add keptBound le_rfl).trans w) lt
  filter_upwards [hb.gold,frost,price] with k gold fk pk
  exact frost_waste gold h.grains fk hd hd' hu ht hq hq' pk

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
