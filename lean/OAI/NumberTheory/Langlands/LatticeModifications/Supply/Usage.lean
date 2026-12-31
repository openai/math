module

public import Mathlib.Topology.Instances.Rat
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Kit

/-!
# Supply limits

A `Usage` works within a supply and leaves spare batches by a uniform
gate (important for interpreting words at component nodes). A width
is certified when the exact nominal width is approaching the target
*from above*, and from within the same face. Note that the constraint
of staying in the face is on the **sum**, allowing signed cancellations.

Actual positivity estimates also on unrestricted uses (e.g. late
markers). Refill uses growing batches, avoiding absolute sum budgets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter Topology

variable {I : Type}

/-- Leaves ≥`f n` buffer (gated uniformly in design size n). -/
def Buffered (U : UFrame I) (p : Addr → ℕ) (A : I → Tokens) : Prop :=
  ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ᶠ i in U.f, ∀ t ∈ A i, p t.addr + f t.addr.n ≤ t.addr.n

abbrev BatchSpare (U : UFrame I) (A : I → Tokens) : Prop :=
  Buffered U Addr.batch A

abbrev RoleSpare (U : UFrame I) (A : I → Tokens) : Prop :=
  Buffered U Addr.role A

structure Spare (U : UFrame I) (A : I → Tokens) : Prop where
  batchSpare : BatchSpare U A
  roleSpare : RoleSpare U A

/-- Basic eligibility, without spare room (sufficient for estimates). -/
structure Allowed (U : UFrame I) (K : I → Kit)
    (F : Face) (A : I → Tokens) : Prop where
  valid : ∀ᶠ i in U.f, A i ⊆ (K i).tokens
  fits : ∀ᶠ i in U.f, (A i).Fits F

/-- Usage in indicated roles, leaving spares. -/
structure Usage (U : UFrame I) (K : I → Kit)
    (F : Face) (r : I → Set ℕ) (A : I → Tokens) : Prop
    extends Allowed U K F A where
  regular : ∀ᶠ i in U.f, (A i).Regular
  roles : ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr.role ∈ r i
  spare : Spare U A

structure Approaches (U : UFrame I) (F : Face)
    (y : I → Col → ℚ) (x : Col → ℚ) : Prop where
  supports : F.supports x
  current : ∀ᶠ i in U.f, F.supports (y i)
  le : ∀ᶠ i in U.f, x ≤ y i
  tendsto : Tendsto y U.f (𝓝 x)

/-- Width certificate. -/
abbrev HasWidth (U : UFrame I) (F : Face) (A : I → Tokens) (x : Col → ℚ) : Prop :=
  Approaches U F (fun i => (A i).width) x

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
