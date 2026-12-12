module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.Pole
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Spec

/-!
# Pole flavor and vertical output statement

For the cloud estimates we use families indexed by probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Curves

variable {p : ℕ} [Fact p.Prime] {l : ℕ} {L : Line ℚ} {A : Cover L} {I : Type}

namespace Cloud

open PX

variable (g : Cloud p l A I)

/-- A family with pole allowance c. -/
structure Family (c : ℕ) where
  Z : Disc p l g.R
  jump : Z.Jump
  event : Probe p → g.Event
  sheet : A →ₐ[L.R] D
  scalar (σ) : g.scalar (event σ) (Xk p) = Z.x σ
  θ (σ : Probe p) (a : A) :
    Z.θ (g.ev (event σ) (Polynomial.C (ι p A a))) = σ (sheet a)
  eps : Z.Pole L.d c (fun σ ↦ g.ev (event σ) Polynomial.X)
  shift (i : I) : Z.Pole L.d c (fun σ ↦ g.shift (event σ) i)

/-- Coverage by families. -/
def HasPoles (c : ℕ) : Prop :=
  ∀ ω : g.Event, ∃ (F : g.Family c) (σ : Probe p), F.event σ = ω

theorem HasPoles.mono {g : Cloud p l A I} {c c' : ℕ}
    (h : g.HasPoles c) (hc : c ≤ c') : g.HasPoles c' := by
  intro ω
  obtain ⟨F, σ, rfl⟩ := h ω
  exact ⟨{ F with eps := F.eps.monotone hc
                  shift := fun i ↦ (F.shift i).monotone hc }, σ, rfl⟩

end Cloud

def PX.flavor (p : ℕ) [Fact p.Prime] (L : Line ℚ) : Flavor p L :=
  fun _ c _l _ _A _I g ↦ g.HasPoles c

/-- Vertical estimates for the pole flavor. -/
class VerticalPoles : Prop where
  vertical (p : ℕ) [Fact p.Prime] (B : MumfordTate.L.Base) :
    Vertical p B (PX.flavor p B.line)

end OAI.NumberTheory.Transcendence.Deep
