module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Monic

/-!
# Paying for the vertical pivot drop

The podium is obtained from deferring a larger venue. Imagine that
the latter came from a chamber with tangent-monic certificate (see
`Mount.Monic`). Its charge polynomial is annihilated by a differential
operator, with leading vertical derivative of order d+1. Panel directions
are all affordable out of the horizontal label. The pure aperture direction ξ
differs from the nominal vertical direction by a horizontal overhead.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab


namespace Climb

variable {ι : Type} [Finite ι] {L : Lab ι}

def hor (p : Route Bool ι) : ι → ℝ := p.vec (fun b => if b then 1 else 0)
def vert (p : Route Bool ι) : ι → ℝ := p.vec (fun b => if b then 0 else 1)
def ξ (p : Route Bool ι) (c : ℝ) := vert p - c • hor p
def op (v : ι → ℝ) := Euler.dir (rc v)

/-- Monic charge certificate. μ is the budget for panels.
c is the horizontal overhead amount. -/
def Cert (p : Route Bool ι) (W : Venue L) (d : ℕ) (c μ : ℝ) :=
  ∃ (I : Type) (s : Finset I) (r : I → ℕ) (u : I → ι → ℝ),
    ∑ i ∈ s, r i = d ∧
    (∀ i ∈ s, L.Fits (u i) (μ • hor p)) ∧
    ∀ X, Euler.diff (op (ξ p c) *
      ∏ i ∈ s, AG.Tangent.poly (r i) (op (u i)) (op (ξ p c))) (W.P.χ X) = 0

/-- Drop constant criterion. Uniform for D,d,c,μ fixed. -/
def ConstantWorks (D d : ℕ) (c μ A : ℝ) :=
  0 < d → d ≤ D → 0 < c → 0 < μ →
  ∀ {σ : Type} [Finite σ] {M : Lab σ} (W : Venue M), W.P.Bench D →
  ∀ (p : Route Bool σ), p.Safe (orthant Bool) M → Cert p W d c μ →
    let V := W.defer (orthant Bool) p
    ∀ z : ℂ, 0 < z.im → ∃ F, Price.Drop (fun w => V.P.price (Podium.pos z w)) F D d z.im A

def constant (D d : ℕ) (c μ : ℝ) : ℝ := Classical.epsilon (ConstantWorks D d c μ)

/-- Canonical price key offered by the peak argument.
Parameters **input** C and μ are per-slot as in `Ceremony`.
Charge budget is doubled here because we can use the average
of the two slot width vectors as our horizontal fee ruler. -/
def key (D d : ℕ) (C μ : ℝ) : Key :=
  ⟨d, D, 2*C, Price.peak.γ D, Price.peak.bound D (constant D d (2*C) (2*μ))⟩

lemma key_ok {D d : ℕ} {C μ : ℝ} (pos : 0 < d) (le : d ≤ D) (hc : 0 < C) :
    (key D d C μ).OK :=
  ⟨pos, le, mul_pos (by norm_num) hc, Price.peak.pos D, Price.peak.le_one D,
    Price.peak.one_le D _⟩

end Climb

class ClimbLaw : Prop where
  works (D d : ℕ) (c μ : ℝ) : Climb.ConstantWorks D d c μ (Climb.constant D d c μ)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
