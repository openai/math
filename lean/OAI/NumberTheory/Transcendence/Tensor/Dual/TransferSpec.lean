module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
public import OAI.NumberTheory.Transcendence.Shared.ZariskiCurve
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Arith.Often

/-!
# One-step transfer criterion

This criterion is designed in particular for the arithmetic transfer
in paper 4, in a direct archimedean-reference version.

A model belongs to a moderately priced packet (Zariski closure of a family
of atoms). On a positive proportion of conjugates it admits a close
approximation from a discounted packet.

Models have bounded arithmetic height, and we are then allowed to take
**Zariski closure** of this whole construction at the reference embedding.
Still we cannot come too close to the actual shared-label tensor.
The proof uses the high-multiplicity obstruction from `Spec`.

The affine height uses natural logs; precision, atom size bounds and
tensor prices use bits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {X : Type}

/-- Packet: Zariski closure of atoms in the complex format. -/
def packet (L : Layout Plane X) (B p : ℝ) : Set (X → ℂ) :=
  zcl {U | ∃ a : X → qbar, Atom (TP L) B p a ∧ (fun x => (a x : ℂ)) = U}

/-- Model saving price at many conjugates. -/
structure Saving (L : Layout Plane X) (B crude cheap H δ Q : ℝ) (T : X → qbar) : Prop where
  packet_mem : (fun x => (T x : ℂ)) ∈ packet L B crude
  height : Arith.affineHeight T ≤ H
  close : Arith.Often δ fun σ => ∃ U ∈ packet L B cheap,
    ∀ x, ‖(σ (T x) : ℂ) - U x‖ ≤ (2 : ℝ)^(-Q)

/-- Transfer obstruction, assembly node. -/
class Transfer : Prop where
  obstruction {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
      (hY : IsTarget L Y w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 1000 ≤ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hg' : g ≤ 1) (hd : 1000 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T, TP L T (w + h))
      (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
      (hrate : 10^4 * √θ * d ≤ g)
      {H δ Q P : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
      (hsaving : 10^10 * B * h/g + 10^4 * H ≤ δ * Q * θ)
      (href : 10^10 * B * h/g ≤ P * θ)
      {U : X → ℂ}
      (hU : U ∈ zcl {V | ∃ T, Saving L B (w+d) (w-g) H δ Q T ∧
        (fun x => (T x : ℂ)) = V})
      (hclose : ∀ x, ‖Y x - U x‖ ≤ (2 : ℝ)^(-P)) :
    False

end OAI.NumberTheory.Transcendence.Tensor.Dual
