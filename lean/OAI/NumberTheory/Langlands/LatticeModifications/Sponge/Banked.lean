module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
public import OAI.NumberTheory.Langlands.Mask.Basic

/-!
# Physical gates over fine partitions

The error can be made as small as desired relative to each *individual*
mask's area, for all pieces in sufficiently fine partitions. No uniformity
across different beats.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} [Serre.Available.{0}]
  {Z : Type} [GeneralizedBooleanAlgebra Z]

def Banked (s : Station I) (r : Recipe s.U p Z)
    (area : Z → ℝ) (κ : ℝ) (S T : Finset ℕ) (x y : Qty) : Prop :=
  ∀ {X Y}, Beat M s S T x y 1 1 X Y → ∀ ε > 0, ∀ Ω,
    ∀ᶠ π : Finpartition Ω in atBot, ∀ z ∈ π.parts,
      Cushion (fusion M X Y) (r.k (x+y) _ z) (κ * area z) (ε * area z)

variable {s : Station I} {r : Recipe s.U p Z}
  {area q : Z → ℝ} {κ : ℝ} {S T : Finset ℕ} {x y : Qty}

/-- It suffices to pass a PG estimate at each mask, with damage cost that
can be made arbitrarily small on all pieces of fine partitions. -/
theorem banked {ι : Type} {l : Filter ι} [l.NeBot] {damage : ι → ℝ}
    (nn : ∀ z, 0 ≤ area z) (t : Tendsto damage l (𝓝 0))
    (price : ∀ {X Y}, Beat M s S T x y 1 1 X Y →
      ∀ z, q z * len _ (meal s.U p Y) = κ * area z)
    (earn : ∀ᶠ i in l, ∀ Ω, ∀ᶠ π : Finpartition Ω in atBot, ∀ z ∈ π.parts,
      0 < area z → PG s r z S T x y (q z) (damage i)) :
    Banked s r area κ S T x y := by
  intro X Y b ε hε Ω
  have small : Tendsto (fun i => damage i * len _ (meal s.U p X) * κ) l (𝓝 0) := by
    simpa using (t.mul_const (len _ (meal s.U p X))).mul_const κ
  obtain ⟨i,hi,eg⟩ := ((small.eventually_le_const hε).and earn).exists
  filter_upwards [eg Ω] with π hp z hz
  rcases (nn z).eq_or_lt with he|he
  · rw [← he, mul_zero, mul_zero]
    intro V
    simpa using (gap_nonneg ..)
  · have h := hp z hz he zero_lt_one zero_lt_one b
    rw [Physical, price b, ← mul_assoc] at h
    intro V
    exact (h V).trans (add_le_add_right (mul_le_mul_of_nonneg_right hi (nn z)) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
