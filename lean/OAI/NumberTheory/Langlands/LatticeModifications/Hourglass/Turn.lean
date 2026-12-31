module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Physical

/-!
# Turning the hourglass: test words
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}

def mixed (I : Type) : Roles I := fun _ => Set.univ

structure Turn (s : Station I) (l : Hardware I) where
  Y : I → Tokens
  width : ℝ
  usage : Usage s.U s.K s.F (mixed I) Y
  limit : Tendsto (fun i => ((Y i).width l.col : ℝ)) s.U.f (𝓝 width)

namespace Turn
variable (y : Turn s l)

/--
Nominal spotting criterion. Used when sheet is a scheduled tester packet.
The last clause requests positivity even at a vertex with vacant term set.
-/
structure Opens {N : I → Ac.{0}} (p : Sheet N Idle) : Prop where
  disjoint : ∀ᶠ i in s.U.f, Disjoint (y.Y i) (p.box.use i)
  positive : 0 < y.width + (p.tag.width l.col : ℝ)

structure OpensFast (β : I → Badge) {N : I → Ac.{0}} (p : Sheet N Idle)
    : Prop extends y.Opens p where
  behind : ∀ᶠ i in s.U.f, ∀ b ∈ l.base i (p.box.use i), l.slower i b (β i)

/-- Fastest scanner among base badges. -/
def First (β : I → Badge) : Prop :=
  ∀ᶠ i in s.U.f, β i ∈ l.base i (y.Y i) ∧
    ∀ b ∈ l.base i (y.Y i), b ≠ β i → l.slower i b (β i)

theorem First.front {y : Turn s l} {β} (f : y.First β) : l.Front s y.Y β :=
  ⟨y.usage.toAllowed, y.usage.spare, f⟩

end Turn

theorem pays_exists (s : Station I) (M : Machine I) (pos : ∀ i b, 0 < l.rate i b)
    (β : I → Badge) : ∃ h : Battery M, l.Pays M s β h := by
  choose h g using fun i => (M.bench i).has_rank ((l.rate i (β i))⁻¹)
    (inv_nonneg.mpr (pos ..).le)
  refine ⟨h, tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)⟩
  dsimp only
  rw [g,inv_mul_cancel₀ (pos ..).ne']

/-- Structural conditions at a single-colour endpoint. -/
structure Bare (s : Station I) (l : Hardware I) : Prop where
  face : s.F = {l.col}
  support {A} : Allowed s.U s.K s.F A →
    ∀ᶠ i in s.U.f, s.F.supports (A i).width
  rate : ∀ i b, 0 < l.rate i b

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
