module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Contact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI

/-!
# Tangent subgroup and restoration condition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Jet _root_.MeasureTheory
open scoped Pointwise

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]

def tangent (m : PrimeMotion P G) (p : Nat.Primes) (e : P.Eval p) :
    Set (TimeGroup G) :=
  {z | CoreStab m.sample p e z}

/-- Closed subgroup with time projection exactly `ℤ * logPrime p`. -/
structure Pulse (D : Set (TimeGroup G)) (p : Nat.Primes) : Prop where
  group : ∃ H : Subgroup (TimeGroup G), D = H
  closed : IsClosed D
  time : ∀ z ∈ D, ∃ j : ℤ, z.1.toAdd = j * logPrime p
  hit : ∀ j, (slice D p j).Nonempty

variable [MeasurableSpace G]

/-- Slice support contains no nontrivial translated subgroup. -/
def SmallSupport (Ω : Measure (TimeGroup G)) (p : Nat.Primes) : Prop :=
  ∃ j : ℤ, 0 < j ∧ ∀ H : Subgroup G, ∀ h : G,
    let x := j * logPrime p
    (∀ k ∈ H, h * k ∈ onSupport (Ω.restrict (stamp x)) x) → H = ⊥

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ} {t : Tape P L}

/-- Phase extends to additional tape primes with a small slice. -/
def Restoration (l : t.Label G) (m : PrimeMotion P G) (Ω : Measure (TimeGroup G)) : Prop :=
  ∀ s : Set Nat.Primes, (∀ p ∈ s, p ∈ t.uses ∧ SmallSupport Ω p) →
    ∃ n : PrimeMotion P G, l.Phase n ∧ n.retained = m.retained ∪ s ∧
      ∀ p ∈ m.retained, n.h p = m.h p

theorem pulse {l : t.Label G} {m : PrimeMotion P G}
    (a : CoreMotionLaws l m.sample) {p} (hp : p ∈ t.uses) (e : P.Eval p) :
    Pulse (tangent m p e) p := by
  obtain ⟨h,hh⟩ := a.pitch_exists hp e
  let H : Subgroup (TimeGroup G) :=
    { carrier := tangent m p e
      mul_mem' := a.mul hp
      one_mem' := by simpa [tangent] using a.zpow hp hh 0
      inv_mem' := fun hz => by simpa [tangent] using a.zpow hp hz (-1) }
  refine ⟨⟨H,rfl⟩,a.closed hp e,fun _ => a.time hp, fun j => ⟨h ^ j,?_⟩⟩
  change (_,_) ∈ tangent m p e
  have pow : pitch p h ^ j = (Multiplicative.ofAdd (j * logPrime p), h ^ j) :=
    Prod.ext (by simp [pitch, ← zsmul_eq_mul]) rfl
  rw [← pow]
  exact a.zpow hp hh _

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
