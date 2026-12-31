module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Thermostat
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Oven
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Swap
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Yield

/-!
# Variable-dust thermostat

Auxiliary estimates in Paper 4 for Paper 5 literal `d+1` dust.
At the same dials as `Kiln.Thermostat`, the extra
heat (`Strings.Oven`) provides extra gate/fee output
for the same era but **any** freshly issued grains.

For the bounds we use binary mills. We don't require strict
kernels, only the ordinary full-carrier cycles and the
`Needle.HasSlack` estimate for their discrepancy against
the full binary kernel.

-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply

open Filter Kiln Vacuum Needle

section
variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {m : Mill K Badge} {G : TFun K N} {g : Chart m G}

/-- Conditions at one year. -/
structure Clean (ρ : K → ℝ) (p : Cost N) (F : Badges) (ar : Badges → ℕ+)
    (R : Repair g) : Prop where
  valid : R.issue.Valid F
  light : R.issue.Light ρ F
  ready {j} : j ∈ F.powerset → Strings.Ready (ar j) ρ (R.issue.duo {j} j)
  actor : R.weave.Valid F
  slack : HasSlack R.weave p F

end

variable {I : Type}

section
variable {K N : I → Ac.{0}} [∀ i, Tensor (K i)] [∀ i, Tensor (N i)]
variable {m : ∀ i, Mill (K i) Badge} {G : ∀ i, TFun (K i) (N i)}

/-- Vacuum output on changing the grains. -/
def Durable (U : UFrame I) (ρ : ∀ i, K i → ℝ) (g : ∀ i, Chart (m i) (G i))
    (p : ∀ i, Cost (N i)) (S : Shelf) (T : Tune) (r : I → RateCard)
    (v : Volume) : Prop :=
  ∀ (ar : Badges → ℕ+) (R : ∀ i, Repair (g i)),
    (∀ᶠ i in U.f, Clean (ρ i) (p i) S.inventory ar (R i)) →
    Yield U S T r p (fun i => (R i).weave) ar v

end

structure Respected (s : Stove) (ρ : s.K → ℝ) : Prop where
  rank X : s.G.rank (s.F X) = ρ X
  actual k X : (s.A k).c.rank (s.J k X) = ρ X

def Robust (d : Dial) (T : Tune) : Prop :=
  ∀ {I : Type} {U : UFrame I} {S r s v}, Baked U S d r s v →
    Strings.Oven (era U s) S d (fun w => r w.1)
      (fun w => (s w.1).A w.2) (fun w => ((s w.1).h w.2).book) v →
    ∀ {ρ}, (∀ᶠ i in U.f, Respected (s i) (ρ i)) →
      Durable U ρ (fun i => (s i).g) (fun i => (s i).G.counter) S T r v

class SootKit : Prop where
  robust (d : Dial) : ∃ T, Good d T ∧ Robust d T

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
