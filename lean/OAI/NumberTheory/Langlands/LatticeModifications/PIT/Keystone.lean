module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease

/-!
# Keystone criterion

Hypotheses for a single office giving clearance. Typical fees:
one slot, possibly with yaws; or bare.
Require ability to start at any of a shrinking sequence
of pure widths (here on a ray), high ticket covering.
Require label injectivity.
Masks may otherwise be used freely, but verification concerns
only this office.

For the proof by draft offers:
* work at prefixes (probe
  shifts) at these widths relative to the challenged term;
* solve high-ticket lift columns producing nearly full trims;
* shrink by diagonalization to a pulsing solution;
* movement shots for port and residual columns are paid
  by the corresponding literal fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

/-- Label separates fees. -/
def Heading.Injective (h : Heading D ι) (F : Face) :=
  ∀ x y a b, F.supports x → F.supports y →
    h.label x a = h.label y b → x = y ∧ a = b

/-- Start on a ray. -/
def Office.Ray (o : Office M D) (s : Station I) (h : Heading D ι) :=
  ∃ x : Qty, ∀ t : ℚ, 0 < t →
    h.live (t • x) 0 ∧ OrdLE s (t • x) ⊤ (o.duo.hi 0)

/-- Office with full foundation and regularity. -/
structure Office.Fluent (o : Office M D) (s : Station I) (h : Heading D ι) : Prop where
  aboard : Aboard s o.lamp
  heading : h.Valid s.F
  regular : o.duo.Regular s h

/-- Keystone criterion for a good tester. -/
structure Keystone (e : Edict M D ι) (o : Office M D) : Prop where
  basic : e.Basic
  guard : e.guard = .any M
  inj : e.head.Injective e.st.F
  rise : e.Rise
  aboard : Aboard e.st o.lamp
  floor : unitFloor e.st o.lamp
  regular : o.duo.Regular e.st e.head
  ray : o.Ray e.st e.head
  basis : basis e.st e.head o ≤ e.toOrders
  appro : o.Approves e.st e.st.Open e.head e.toOrders

theorem Keystone.fluent {e : Edict M D ι} {o : Office M D} (h : Keystone e o) :
    o.Fluent e.st e.head :=
  ⟨h.aboard, h.basic.heading, h.regular⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
