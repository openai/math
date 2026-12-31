module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Film
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.TesterFuse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The through-fog category

Given films (hearts with cost via depth and rescaling), a gauge u (units in each year),
and an ultrafilter on years, take the Serre quotient of the product of the
hearts, killing objects with cost infinitesimal in the gauge.

No boundedness assumption or restriction. Moving from this big
category to an ordinary measured one is done on the *short*
(depth-killed) objects of bounded cost. However, here we do have
a generalized cost, namely the (possibly infinite) limit cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology ENNReal

/-- Gauged film stream. -/
structure Fog (I : Type) where
  U : UFrame I
  p : I → Film
  u : I → ℝ := fun _ => 1
  pos : ∀ i, 0 < u i := by intro; exact zero_lt_one

namespace Fog

variable {I : Type} (g : Fog I)

abbrev C (i) := (g.p i).C
abbrev sky := Ac.pi g.C

/-- Yearly cost. -/
def cost (X : g.sky) (i : I) : ℝ :=
  (g.p i).ν (X i) / g.u i

theorem nonneg (X : g.sky) (i) : 0 ≤ g.cost X i :=
  div_nonneg ((g.p i).nonneg _) (g.pos i).le

variable {X Y Z : g.sky}

theorem cost_zero : g.cost 0 = fun _ => 0 := by
  funext i
  change (g.p i).ν 0 / _ = _
  rw [Film.cost_zero,zero_div]

theorem cost_monic {f : Mor X Y} (h : f.Monic) (i) :
    g.cost X i ≤ g.cost Y i :=
  div_le_div_of_nonneg_right ((g.p i).monic (f.monic_pi_iff.mp h i)) (g.pos i).le

theorem cost_epic {f : Mor X Y} (h : f.Epic) (i) :
    g.cost Y i ≤ g.cost X i :=
  div_le_div_of_nonneg_right ((g.p i).epic (f.epic_pi_iff.mp h i)) (g.pos i).le

theorem cost_exact {f : Mor X Y} {k : Mor Y Z} (h : ExactA f k) (i) :
    g.cost Y i ≤ g.cost X i + g.cost Z i := by
  unfold cost
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    ((g.p i).exact ((ExactA.pi_iff f k).mp h i)) (g.pos i).le

/-- Cost-thin objects form a Serre class. -/
def thin : Serre g.sky where
  null X := Tendsto (g.cost X) g.U.f (𝓝 0)
  zero := g.cost_zero ▸ tendsto_const_nhds
  exact {_ _ _ _ _} h :=
    ⟨fun y => ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (g.nonneg _) (g.cost_monic h.monic),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (g.nonneg _) (g.cost_epic h.epic)⟩,
      fun ⟨x,z⟩ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using x.add z) (g.nonneg _) (g.cost_exact h.exact)⟩

variable [Serre.Available.{0}]

opaque quo : g.thin.Quo :=
  g.thin.quo

@[instance_reducible]
def world := g.quo.cat

instance : Abel g.world :=
  inferInstanceAs (Abel g.quo.cat)

/-- Through-fog functor. -/
@[instance_reducible]
def F : AF g.sky g.world :=
  g.quo.F

theorem exact : g.F.Exact :=
  g.quo.exact

theorem zero_iff (X) :
    aid (g.F X) = 0 ↔ Tendsto (g.cost X) g.U.f (𝓝 0) :=
  (g.quo.null_iff _).symm

def ν (X : g.world) : ℝ≥0∞ :=
  limUnder g.U.f (fun i => ENNReal.ofReal (g.cost (g.quo.repr X) i))

/-- Through-fog as a fusion. -/
@[instance_reducible]
def fuse : Fuse g.C g.world :=
  ⟨g.F,g.exact⟩

end Fog

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
