module

public import OAI.NumberTheory.Langlands.LatticeModifications.Zither.Harp.Lyre
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Salon
public import OAI.NumberTheory.Langlands.LatticeModifications.Spire.Stays

/-!
# Station planning

Ingredients for horizontal appointments on both slots using a common
palette and order aperture; before choosing fan maps and before actors.
Small companion to scene/booking credentials. Geometric and marking
eligibility beyond this (sky, festival, etc.) imposed separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Zither

set_option autoImplicit false
open Wall Supply Mandate Moray Filigree ArithmeticShtukas

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes} {l : S.Scope q}
  {g : Rise l Unit} {t : Terrain l (fun _ => g.y ())} {θ : Choreo.Tune l (g.y ())}

/-- An allowance: revenue cap for two tickets (one per side, hence the ordering)
from the revenue of a fan submap on the second side whenever that submap
also slides into the first map throughout the mask closure (and wage gaps allow). -/
def Harp.allow (p : Harp g t θ) (v : Bool → S.FanMap)
    (b : Bool) (x : PIT.Qty) (z z' : ℚ) (Ω : Anchor.Plaque S) (δ : ℝ) : Prop :=
  0 < z ∧ 0 < z' ∧
  ∃ w : S.FanMap, w.Sub (v (!b)) ∧
    (∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (∀ i, γ ≤ θ.w i) ∧ (p.j : ℝ) < ((z : ℝ) - z') * γ) ∧
    (∀ d ∈ closure (Ω : Set _), w.Slides (v b) (if b then d else d⁻¹)) ∧
    δ = p.xi w x z' Ω

/-- Two-sided apertures, wages and allowed transitions. -/
@[instance_reducible]
def Harp.zoom (p : Harp g t θ) (v : Bool → S.FanMap) :
    Primetime.Zoom θ.pair (Anchor.Plaque S) where
  σ := p.strait
  aperture _ := p.a
  d _ := S.clock.totalDim
  xi b := p.xi (v b)
  cross := p.cross v
  allow := p.allow v

/-- Palette planning for `t` and `θ`. -/
structure Plans (g : Rise l Unit) (t : Terrain l (fun _ => g.y ()))
    (θ : Choreo.Tune l (g.y ())) where
  K : Set S.clock.Color
  salon : Salon g
  j : ℚ
  a : ℚ

namespace Plans

variable (p : Plans g t θ)

abbrev pantry := p.salon.pantry
abbrev harp : Harp g t θ := ⟨p.j, p.a, p.salon.flare.toBrocade⟩
abbrev P := p.harp.P
abbrev rate (D : Daylight S) := p.pantry.rate D p.K

/-- Palette eligibility shared by both slots. -/
structure Harmonious (D : Daylight S) (r : Reservoir) : Prop where
  stock : p.salon.Stock r
  stamp : p.P.s.q = peak g
  belt : Belt g p.K
  colors : ∀ i ∈ p.P.F, t.colors i ∈ p.K
  j_pos : 0 < p.j
  pos : 0 < p.a
  lt : p.a < p.rate D

variable {p} {D : Daylight S} {r : Reservoir}

lemma Harmonious.gate (h : p.Harmonious D r) (good : p.P.Good) (b : Bool) :
    p.pantry.Gate r p.K t (p.P.side b) (p.P.s.slot b) := by
  have sub : p.P.side b ⊆ p.P.F := by cases b; exact p.P.left; exact p.P.right
  exact {
    valid := h.stock.valid
    fits := good.fits.mono sub
    slots := by cases b; exact good.left; exact good.right
    pins := (good.stays.at_slot b).trans h.stamp
    belt := h.belt
    colors := fun i hi => h.colors i (sub hi) }

end Plans

end OAI.NumberTheory.Langlands.LatticeModifications.Zither
