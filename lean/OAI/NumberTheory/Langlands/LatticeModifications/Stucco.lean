module

public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.Tiling

/-!
# Shared nets on the arch plaque

For the multigrid comparison in P4 `box:generate-grid`; see also
`box:grid-cost`. Use cube tiles at each badge's own diamond
scale and frame.
Every fastest net point is assigned to one branch at each resolution,
each branch gives an asymptotically efficient net at its own resolution,
and the cost of points with labels outside the plaque is negligible
even branch by branch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open MGL Filter

abbrev Chip.rim (x : Chip) (m : Micro) :=
  (1 + x.eta m) * x.side m

lemma Chip.side_le_rim (x : Chip) (m : Micro) :
    x.side m ≤ x.rim m :=
  le_mul_of_one_le_left (x.side_pos m).le (le_add_of_nonneg_right (by positivity))

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}

/-- The labels in the arch footprint. -/
def Plinth.addresses {k} {v : I → Venue l y} (X : Plinth v k) (i : I) : Set (AutoSpace S.n F) :=
  {x | ∃ r ∈ X.root i, x ∈ r.addr '' X.mask}

namespace Station

variable (r : Station I l y)

abbrev sideLen (i : I) (b) := (r.x b).side (r.micro i b)

abbrev sideMass (i : I) (b) := S.chart.mass (r.sideLen i b)


lemma sideMass_pos (i : I) (b) : 0 < r.sideMass i b :=
  S.chart.mass_pos (Chip.side_pos ..)

def mixes (i : I) (f b : Badge) :=
  CubeChart.branches S.chassis.g (r.sideLen i f) (r.sideLen i b)

lemma mixes_pos (i f b) : 0 < r.mixes i f b := CubeChart.branches_pos ..

lemma mixes_self (i f) : r.mixes i f f = 1 := CubeChart.branches_self ..

open scoped Classical Finset

/-- Shared arch net on slot number `k`; `f` fastest at that slot.
Counts include points outside the mask. -/
structure Stucco (U : UFrame I) (A : Badges) (k : ℕ) (f : Badge)
    (X : Plinth r.v k) where
  n : I → ℕ
  label (i) : Fin (n i) → AutoSpace S.n F
  branch (i b) : Fin (n i) → Fin (r.mixes i f b)
  tier : ∃ m, ∀ᶠ i in U.f, ∀ j, label i j ∈ S.levels m
  ratio : ∀ b ∈ A.atSlot k,
    Tendsto (fun i => (r.mixes i f b : ℝ) * r.sideMass i f / r.sideMass i b) U.f (nhds 1)
  count : Tendsto (fun i => (n i : ℝ) * r.sideMass i f) U.f (nhds X.area)
  counts : ∀ b ∈ A.atSlot k, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U.f, ∀ w,
      |#{j | branch i b j = w} * r.sideMass i b - X.area| ≤ ε ∧
      #{j | branch i b j = w ∧ label i j ∉ X.addresses i} * r.sideMass i b ≤ ε
  recenter : ∀ (B : Badges), B ⊆ A → Flight U B r.x r.micro → ∀ b, r.Fast U B k b →
    ∀ᶠ i in U.f,
      ∀ x ∈ X.addresses i, ∀ g : Badge → Offset S.n F,
        (∀ a ∈ B.atSlot k, g a ∈ (S.chartAt (r.x a).style).cube (r.sideLen i a)) →
        ∀ w, ∃ j, branch i b j = w ∧
          ∀ a ∈ B.atSlot k,
            ∃ h ∈ (S.chartAt (r.x a).style).cube ((r.x a).rim (r.micro i a)),
              (a = b → h ∈ (S.chartAt (r.x a).style).cube (r.sideLen i a)) ∧
              (Offset.adel (g a))⁻¹ • x = (Offset.adel h)⁻¹ • label i j

end Station

/-- Utility interface for the net. -/
class HasStucco (S : FieldSetup F) : Prop where
  exists_pack {p : Nat.Primes} {l : S.Scope p} {y} {I : Type*}
      {r : Station I l y} {U : UFrame I} {A : Badges} {k f} {cost : ℝ} {X : Plinth r.v k} :
    Flight U A r.x r.micro → r.Fast U A k f → X.Good U cost →
      Nonempty (r.Stucco U A k f X)

end OAI.NumberTheory.Langlands.LatticeModifications
