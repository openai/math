module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.OccupationBits
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplatePresentations

/-!
# Literal match and visibility pins
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

open Presentation

variable {ι : Type} {b : ChargeScale ι} {X : Safe b.arch}
    {S : Safe b.arch → Type*} [Wires S]

/-- An actual SVD matching the state. -/
def Matched (g : Tube X) (x : S X) : Prop :=
  ∃ u v : Tube X, (∀ i, Uni (u i)) ∧ (∀ i, Uni (v i)) ∧
    run (glide u) x = x ∧ run (glide v) x = x ∧
    ∃ d, g = u * power d 1 * v ∧ Shields x d

/-- Local visibility: column label at site y reveals the row label x on support.
Pattern of FlagTests.Visible (Relay). -/
def Window (Y : Type) (y : ℝ) (g : Gen Y) : Prop :=
  ∃ c : g.portLayout.port → Y, g.portLayout.net.At y c ∧
    ∀ x z, g.mat x z ≠ 0 → x = c z

section
variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

local notation "Raw" => Dome F.C F.Bin

structure ScalarReadingLaws : Prop where
  scalar {X : Safe F.b.arch} (x : Raw X) (h : FilteredBounds x)
    (p : ∀ i, X i → ℂ) : Matched (bend p) x
  guards {X Y : Safe F.b.arch} (m : MaskRel X)
    (a : Raw (X ◇ Y)) (h : Guards a m)
    (g : ∀ i, X i → ComplexGL (Y i)) (t : Through m g) :
    Matched (Tube.blocks g) a
  colors {X Y : Safe F.b.arch} (m : MaskRel X)
    (x : Raw X) (y : Raw Y) (h : Guards (x ⊠ y) m)
    (gl : FilteredBounds x)
    (g : ∀ i, X i → ComplexGL (Y i)) (t : Through m g)
    (s : ∀ i, X i → ℂ) :
    Matched (tinted s g) (x ⊠ y)
  windows (L : PeriodBounds.FlagTests.Laced F.C)
    {X : Safe F.b.arch} {x : Raw X} {t} (tap : DigitWindows t x) :
    ∃ a : CoreState (Hall F.C) X, ∃ p : PeriodBounds.FlagTests.Track X,
      Dome.put F.Bin a = x ∧ a.val.val = p.lat F.C ∧
        ∀ i, Window (X i) (F.k * t * F.C.step i) (p.tile i).gen
end

open QuartOccupation

structure TapPins : Prop where
  reader [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] :
    ScalarReadingLaws F
  pane {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (A : Matrix Y Z ℂ) (c : Z → Y) (h : ∀ x z, A x z ≠ 0 → x = c z)
    (p : Y → ℂ) :
    Matrix.diagonal p * A = A * Matrix.diagonal (p ∘ c)
  ice {N : ℕ} (a : Wing) (f : Rack N ℂ) (θ : Rack N ℝ) :
    turn (flag θ) (pairedQuartGate a .ice f) =
      pairedQuartGate a .ice (fun i => (rot (θ i))⁻¹ * f i)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
