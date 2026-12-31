module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Spring
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shift

/-!
# The jet sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {L : ℝ} {t : Tape B.P L} (r : Spring B t)

def pre (n : ℕ) : SeedJet t C where
  jet Z A Y := r.send Z (s.corr n A Y)

variable (n : ℕ) {A : B.R.N} {Y : NC A}

theorem pre_cross {p k I J x y} (w) (h : Member D A Y) (hp : p ∈ t.uses)
    (cr : Cross p k I J x y) : Crossed (pre s r n) Y p I J w x y :=
  r.slots.cross (r.core (s.scalar (t := n) h)) hp cr w

theorem pre_forward {Z Z' f} (hf : Compat t Z Z' f) (h : Member D A Y) :
    ((B.R.ofN (A ⊗ₒ C)).gen ◁ₐ f).push ((pre s r n).jet Z Y) ≤
      (pre s r n).jet Z' Y := by
  have hc := r.core (s.scalar (t := n) h)
  cases hf with
  | res w le => exact (r.slots.restrict hc le w).le
  | rad I hp le => exact (r.slots.radix hc hp le I).2.le
  | keep all k =>
    simp only [pre, Spring.send]
    rw [r.keeper all] at hc ⊢
    exact k.leaf _ _ hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
