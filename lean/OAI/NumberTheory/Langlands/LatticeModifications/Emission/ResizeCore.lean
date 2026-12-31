module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Connect
public import OAI.NumberTheory.Langlands.Routes

/-!
# Routes criterion to resize years
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable {x : Years K S} {b : U.Branch V} {y : Years K T}

abbrev Years.Streets (x : Years K S) := ∀ i, (x i).bench.S.Routes

namespace Shift

variable [Serre.Available.{0}]

/-- Support issue on all matching lanes. -/
def Adjusts (k : Shift x b y) (s : x.Streets) (t : y.Streets) : Prop :=
  ∀ᶠ i in U.f, ∀ l : Set ℕ, l.Infinite → ∀ m n h,
    ((k.coil i).day.foot m n h).lens.Issues₂
      ((s i).place l) (fun j => (t j).place l)

theorem Adjusts.connects {k : Shift x b y} {s : x.Streets} {t : y.Streets}
    (h : k.Adjusts s t) {a : x.Layouts} {c : y.Layouts}
    {l : Set ℕ} (hl : l.Infinite)
    (ha : ∀ i, (a i).regionSeed = (s i).place l)
    (hc : ∀ j, (c j).regionSeed = (t j).place l)
    (hs : ∀ i j, (a i).rolesSeed ⊆ (c j).rolesSeed)
    (ht : ∀ i j, (a i).rolesTest ⊆ (c j).rolesTest) :
    k.Connects a c where
  seed := .of_forall fun i => .of_forall (hs i)
  test := .of_forall fun i => .of_forall (ht i)
  authority := by
    simp only [ha, hc]
    exact h.mono fun _ v => v l hl

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
