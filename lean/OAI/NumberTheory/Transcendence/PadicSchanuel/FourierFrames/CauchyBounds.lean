module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TorusFrames
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursions
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Modes

/-!
# Cauchy bounds for Fourier transport

Sampling on two outer annuli supplies the Cauchy bounds for the analytic data of a transition.
The same estimates control the normalized logarithmic determinant.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open Polylogarithm Shape OAI.NumberTheory.Transcendence.Schanuel Presentation Leakage Matrix Filter
open scoped Topology

variable {ι : Type} {w : ThermalScale ι} {s : Shape} {c : s.Code} {i : s.Q}
  {N : ℕ} [NeZero N]

abbrev Action (s : Shape) (N : ℕ) (V : ThermalReg w) :=
  ∀ a, GL s.Wire (ZMod N) →* Equiv.Perm (V a)

variable {V : ThermalReg w}

def stitch (p : Action s N V) (t : s.Label c i N) : Mask V where
  good := t.good
  perm z a := p a (t.jump z)
  locally_eq z hz := (t.loc_jump z hz).mono fun _ h => ⟨h.1, by rw [h.2]⟩
  finite := (Set.finite_range (fun g a => p a g)).subset (by
    rintro _ ⟨_, _, rfl⟩
    exact ⟨_, rfl⟩)

def masks (p : Action s N V) (m : Finset (s.Label c i N)) : Finset (Mask V) := by
  classical exact m.image (stitch p)

lemma mem_masks (p : Action s N V) (m : Finset (s.Label c i N)) (t : Mask V) :
    t ∈ masks p m ↔ ∃ u ∈ m, stitch p u = t := by
  classical exact Finset.mem_image

/-- Tower blueprints. -/
def CauchyTransportEstimates : Prop :=
  ∀ {ι : Type} {w : ThermalScale ι} {s : Shape} {N : ℕ} [NeZero N]
    (c : s.Code) (i : s.Q) (V : ThermalReg w) (p : Action s N V)
    (D : ι → ℕ) [∀ a, NeZero (D a)] (x y : ι → s.Q → ℂ)
    (m : Bool → Finset (s.Label c i N)) (η H B : ℝ),
    100 ≤ H → 1 ≤ B → Tuned w D η H →
    (∀ᶠ a in w.U, ‖spin (x a i)‖ ≤ Real.exp H ∧ ‖spin (y a i)‖ ≤ Real.exp H ∧
      HasLogDisks H B (m false) (x a) (x a) ∧ HasLogDisks H B (m true) (x a) (y a)) →
    let g := fun a => (torusTransport c i (D a) (p a) (x a) (y a)).val
    Nonempty (AnalyticData V D (fun _ => ⊤) η H (fun b => masks p (m b)) g) ∧
      Tendsto (fun a => w.temp a * Real.log ‖(g a).det‖ / Fintype.card (Fin (D a) × V a))
        w.U (𝓝 0)

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
