module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Heat
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Vapor
public import OAI.NumberTheory.Langlands.LatticeModifications.KilnLatch

/-!
# Gate fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open Supply Vacuum Dust
open Filter Topology
open scoped Ac

section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) (m : Mill N Badge) (c : Cell Badge)

def tip : Mor (m.cell c).col (m.term c.A c.G) :=
  bipro.proj (m.cell c).X (Bits.top _)

lemma full_tip : G.Full (tip m c) :=
  G.full_split _ (bipro.incl (m.cell c).X (Bits.top _)) (bipro.incl_proj ..)

def bill (S : G.Cut (m.term c.A c.G)) :=
  G.slack (m.cell c).d (tip m c) S

lemma bill_eq (S) :
    bill G m c S = G.shortfall S + G.cost (clog m G c S) (m.cell c).d ⊥ / G.W :=
  Palet.slack_eq _ (full_tip ..) _

lemma bill_top :
    bill G m c ⊤ = G.counter.cost (m.cell c).d := by
  rw [bill_eq, G.shortfall_top, zero_add, clog, G.cost_counter]
  have k : G.comap (tip m c) ⊤ = ⊤ := top_unique ((G.map_le _).mp le_top)
  unfold tip at k; erw [k]

end

def iceScore (P : Curve) (J : Finset Badges) (a g : ℝ) :=
  bits J * P a - P (a - J.card*g)

variable [Mirror.BoardKit] [SemiRotorKit.{0,0}]
variable {A : Mirror.Gear} {m : Mill A.N Badge}
variable {F X : Badges} {P : Curve} {c : Cell Badge}
  {a g u δ v e t q : ℝ}

lemma frost_waste (gold : m.Gold A F) (sub : c.G ⊆ F.powerset)
    (frost : Slabs A.g (fun h => Frost A.g m.b P c X a g u h δ v e t))
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hu : 0 ≤ u)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hq' : q < 1)
    {S : A.c.Cut (m.term c.A c.G)}
    (hs : bill A.c m c S ≤ (yieldRate c.G δ (iceScore P c.G a g) + q*t)*u) :
    A.c.waste (m.b.mul X c.A (X ∪ c.A)) S ≤
      e*v + q*A.c.rank (m.b.v (X ∪ c.A)) := by
  obtain ⟨n,h,h₀,h₁,H,_,ice,w⟩ := frost
  have grid : A.g.Grid n h := ⟨h₀,h₁⟩
  have price := ice.heat gold sub hd hd' h₀.le grid.bound hu
  rw [mul_assoc] at price
  have hc := gold.light _ sub
  apply pays_waste gold.ready hc
  apply grid.pays hc hq hq'
  apply w _ hc _ (A.g.slab_slim ..)
  rw [← top_sup_eq (A.g.slab h (grid.atTime q) S ⊔ A.c.wr H _), ← A.c.gap_join, mul_assoc]
  apply grid.latch (full_tip ..) price hq hq' (mul_nonneg hu ht)
  exact hs.trans (by unfold iceScore; exact (by ring : _ = _).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
