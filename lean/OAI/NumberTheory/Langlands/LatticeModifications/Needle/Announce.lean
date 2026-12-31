module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Swap
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Toll

/-!
# Rank repair contract

Given a sharp legacy weave, one may replace the grain multiplier
pairs on specified grains and take strict kernels (restricting each
lower input to a designated channel by a linear constraint). This is a
year-specific operation, on finitely many ingredients (we don't require a
single replacement to work for all possible choices of the quotient).

Specifically: Fix an ambient mill on neutral wires,
and a chart presenting an ordinary book of quotient sections on
passive wires in the receiver. Also fix a finite inventory.
Choose the new multipliers on ambient wires. They may need to be
amplified before solving for strict kernels passively. The rank case with
supports supplies this strategy.

* `Shop` abstracts the receiver conditions;
* `Request` specifies inventory, sub-inventory of grain names to
  keep literal, pins supplying replacements for other grains;
* `Replaced` states success of a repair.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust

variable {K : Ac.{0}} [Tensor K] {B : Bench} {H : Heart}

/-- Receiver conditions of the rank case. -/
structure Shop (e : B.Eye H) (G : TFun K B.N) (ρ : K → ℝ) : Prop where
  rich : e.Rich
  faithful : e.eval.Faithful
  spans (Y : H.C) : ∃ X, Nonempty (IsoA (e.eval X) Y)
  split {X Y : H.C} (f : Mor X Y) : f.Epic → ∃ g : Mor Y X, g ≫ₐ f = aid _
  spread : B.HasSpread
  rank (X : K) : B.rank (G X) = ρ X
  covers (Y : B.N) : ∃ X, Nonempty (IsoA (G X) Y)

/-- Prescription. -/
structure Request (m : Mill K Badge) where
  stock : Badges
  old : Finset Badges
  send (j : Badges) : Pin (m.b.v j)

variable {m : Mill K Badge}

structure Request.Good (t : Request m) (ρ : K → ℝ) : Prop where
  subset : t.old ⊆ t.stock.powerset
  sharp {j} : j ∈ t.stock.powerset → j ∉ t.old → (t.send j).Sharp
  light {j} : j ∈ t.stock.powerset → j ∉ t.old → ρ (t.send j).carrier = 1

variable {G : TFun K B.N} {g : Chart m G}

structure Replaced (e : B.Eye H) (ρ : K → ℝ) (t : Request m) (r : Repair g) : Prop where
  -- ambient
  valid : r.issue.Valid t.stock
  light : r.issue.Light ρ t.stock
  good : r.key.Good t.stock
  new {j} : j ∈ t.stock.powerset → j ∉ t.old →
    Pin.Reaches ρ (t.send j) (r.key.pin {j} j)
  keeps : r.Keeps t.old
  noTest {A j} : A ⊆ t.stock.powerset → j ∈ A → j ∈ t.old → r.key.e A j = aid _
  -- received
  quotient : (r.serve g).Quotient t.stock
  strict : Strict r.weave r.select t.stock
  weight : r.mill.Light B.rank t.stock
  slack : HasSlack r.weave e.toll t.stock
  after {c : Cell Badge} : c.Fits t.stock → ∀ {X : H.C} (f : Mor X _),
    f ≫ₐ e.eval.map (r.select.test c) = 0 →
    f ≫ₐ e.eval.map (r.weave.retract c) ≫ₐ e.eval.map (r.weave.inc c) = f
  again : r.Again t.stock t.old
  same {F} : F ⊆ t.stock → F.powerset ⊆ t.old → Weave.Same F r.weave g.weave

class Law : Prop where
  replace {K : Ac.{0}} [Tensor K] {B : Bench} {H : Heart} {G : TFun K B.N}
    {ρ : K → ℝ} {e : B.Eye H} (shop : Shop e G ρ)
    {m : Mill K Badge} {t : Request m} (good : t.Good ρ)
    (mv : m.Valid t.stock) (ml : m.Light ρ t.stock)
    {g : Chart m G} (gv : g.Valid t.stock) (gs : g.weave.Sharp e.toll t.stock) :
    ∃ r : Repair g, Replaced e ρ t r

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
