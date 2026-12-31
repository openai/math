module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Batten
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub

/-!
# Cushion property: rectangle bound at the joint wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {p : Lamps M} [Serre.Available.{0}]
variable {X Y Z : Batch M.N}

abbrev Arm (p : Lamps M) (X : Batch M.N) := ∀ i, Sb (glow p X i)

/-- Annual rectangle. -/
def Pattern.fringe (q : Pattern M X Y Z) (S : Arm p X) : Arm p Z :=
  fun i => batten (p i) (q i) (S i)

/-- Rectangle bound, testing all annual representatives of X-cuts. -/
def Cushion (q : Pattern M X Y Z) (K : Sb (meal U p Z)) (s r : ℝ) : Prop :=
  ∀ S : Arm p X, s * rk ((plank U p).totalSub _ S) ≤
    gap ((plank U p).totalSub _ (q.fringe S)) K + r

variable {q : Pattern M X Y Z}

def gatePrice (q : Pattern M X Y Z) (k : Arm p Z)
    {D E : ∀ i, M.N i} (η : ∀ i, Mor (D i) (M.value Y i ⊗ₒ E i)) (i : I) : ℝ :=
  gap ((p i).eval.map (load (q i) (η i))).range ((p i).wr (k i) (E i))

/-- Gate input: a high asymptotic gap for some representative of K. -/
def Ignites (q : Pattern M X Y Z) (K : Sb (meal U p Z)) (s δ : ℝ) : Prop :=
  ∃ k : Arm p Z, (plank U p).totalSub _ k = K ∧
    ∃ (D E : ∀ i, M.N i) (η : ∀ i, Mor (D i) (M.value Y i ⊗ₒ E i)),
    Tendsto (fun i => (M.bench i).rank (D i)) U.f (𝓝 1) ∧
    Tendsto (fun i => (M.bench i).rank (E i)) U.f (𝓝 s⁻¹) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ i in U.f,
      (1-δ) * len _ (meal U p X) - ε ≤ gatePrice q k η i

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
