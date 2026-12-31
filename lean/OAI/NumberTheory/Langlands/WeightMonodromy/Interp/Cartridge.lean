module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input
public import OAI.ArithmeticGeometry.Langlands.RedLevel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coeff
public import OAI.NumberTheory.Langlands.PortPiece

/-!
# Pressure cartridge for arithmetic interpolation

Intermediate goal en route to `Travel`. Pressure surfaces tuned to
each finite-level Artin quotient. Need energy bounds on good
bands and cheap approximations to wound tags there, uniformly in depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Lab Real

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]

structure Cartridge (X : Input ℓ) (m : ℕ) where
  L : Mill
  C : Climate L.S
  proj : L.K.G →* (X.ρ.level m).G
  pix : (s : Side) → (b : Band) → Pixel (b.shape L.D s)
  label : ∀ s b, (pix s b).pane → (X.ρ.level m).G

namespace Cartridge

variable {X : Input ℓ} {m : ℕ} (c : Cartridge X m)

/-- Address in the wire convention: low forward, high inverse. -/
def wire (s : Side) (b : Band) (i : (c.pix s b).pane) : (X.ρ.level m).G :=
  (match s with
   | .low => id
   | .high => (·⁻¹)
   : (X.ρ.level m).G → (X.ρ.level m).G) (c.label s b i)

def marker {D E : Alphabet} (s : Side) (b : Band) (r : (X.ρ.level m).G → Port E D) :
    (c.L.slot s b).Flag D :=
  (c.pix s b).paint c.L.F (fun i => c.C.tag (r (c.wire s b i)) (√(log (Nat.card E)))⁻¹)

/-- Requirements, at fixed alphabet-size ratio bound Q with uniform constants. -/
structure Valid (Q K : ℝ) (d : ℕ) : Prop where
  works : c.L.Works
  climate : c.C.Valid
  surj : Function.Surjective c.proj
  all : c.L.D.H = ⊤
  threshold : c.L.threshold ≤ K
  good (p : Nat.Primes) : c.L.K.good p ↔ p ∈ X.good
  frob {p} (hp : p ∈ X.good) : IsConj ((X.ρ.level m).proj (fr p)) (c.proj (c.L.K.frob p))
  label (s : Side) {b : Band} (hb : b.Good) (i : (c.pix s b).pane)
      (z : c.L.K.Z) (hz : ((c.pix s b).shape i).thick z ≠ 0) :
    c.label s b i = c.proj z.2
  regular (s : Side) {b : Band} (hb : b.Good) :
    (b.shape c.L.D s).Regular
  energy (s : Side) {b : Band} (hb : b.Good) :
    (b.shape c.L.D s).energy ≤ K * b.w⁻¹^d * b.vol s
  regPixel (s : Side) {b : Band} (hb : b.Good) (i : (c.pix s b).pane) :
    ((c.pix s b).shape i).Regular
  energyPixel (s : Side) {b : Band} (hb : b.Good) :
    ∑ i, ((c.pix s b).shape i).energy ≤ K * ((m + 1) / b.w)^d * b.vol s
  approx (s : Side) {b : Band} (hb : b.Good)
      (D E : ALab finiteKit) (r : (X.ρ.level m).G → Port E.lab D.lab)
      (hD : ∀ x : D, ℓ^m • x = 0)
      (hE : ∀ x : E, ℓ^m • x = 0)
      (hc : 1 < Nat.card E) (hQ : log (Nat.card D) ≤ Q * log (Nat.card E))
      (hr : Winding.IsReading X.ρ m (X.ρ.level m) Set.univ D E (fun g => (r g).piece))
      {T : ℝ} (hT : 1 ≤ T) :
    ∃ (y : (c.L.slot s b).Flag D.lab) (R : ℝ),
      0 ≤ R ∧ R ≤ K * (T / b.w)^d ∧
      y.InRange (-R) R ∧
      (c.L.fee s b).toll R y ≤ ↑(K * (T / b.w)^d * b.vol s : ℝ) ∧
      dist y (c.marker s b r) ≤ K / T

end Cartridge

/-- Uniform cartridge supply goal. -/
def Armed : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Input ℓ) (Q : ℝ), 1 ≤ Q →
    ∃ (K : ℝ) (d : ℕ), 1 ≤ K ∧ ∀ m, 0 < m → ∃ c : Cartridge X m, c.Valid Q K d

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
