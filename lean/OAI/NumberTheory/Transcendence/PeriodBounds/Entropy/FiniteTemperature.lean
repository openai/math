module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.CompressionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.RowStatistics
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Refinements

/-!
# Specification at finite bottom temperature

Builds on D.Sampling, D.Readout; formulae such as in the product
clause restate parts of these modules.
`d^2` is raw squared distance, hence rate normalization `B.v / 2`.
In particular `Reaches` packages both comparisons with this velocity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Filter Topology
open scoped Alphabet

variable [Digit]

open Compression

universe u
variable {ι : Type} {m : ValuedScale ι}
variable {W : Safe m → Type u} [Wires W] [∀ A, MetricSpace (W A)] [IsometricGates W] [Nice W]
variable (E : TemperatureCalibration W) (B : Sites m)

open Repertoire (Clear)

def Shadows {X : Type} [Alphabet X] (P Q : Cuts B.scale X) : Prop :=
  ∃ d : ∀ i, (P i).K → (Q i).K,
    Tendsto (fun i => (unif _).prob (fun x => d i ((P i).key x) ≠ (Q i).key x)) m.U (𝓝 0)

/-- Portion of a weighted Euclidean flat parametrized by three
temperatures (varying over the orthant above bottom b). Weights
from rates; possible degeneracy. Contains samples of both cuts. -/
def Plate {X : Type} [Alphabet X] (P Q : Cuts B.scale X) (p q b : ℝ) : Prop :=
  0 ≤ B.v*q ∧ 0 ≤ B.v*(p-q) ∧ 0 ≤ B.v*(width X - p) ∧
  ∃ F : ℝ → ℝ → ℝ → W (B.row X),
    (∀ l t, b ≤ l → l ≤ t →
      E.sample P b l t = F t t l ∧ E.sample Q b l t = F t l l) ∧
    ∀ x y z x' y' z', b ≤ x → b ≤ y → b ≤ z → b ≤ x' → b ≤ y' → b ≤ z' →
      dist (F x y z) (F x' y' z') ^ 2 =
        B.v / 2 * ((x-x') ^ 2 * q + (y-y') ^ 2 * (p-q) + (z-z') ^ 2 * (width X - p))

structure Registers (X : Type) [Alphabet X] : Prop where
  correct {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) {Y : Type} (f : X → Y) (P : Cuts B.scale X)
      (h : Clear P f) :
    E.sample P b l t = E.read B f b l t
  start {b l : ℝ} (hl : b ≤ l) {Y : Type} (f : X → Y) : E.read B f b l l = E.heat (B.row X) b l
  speed {b l t t' : ℝ} (hl : b ≤ l) (ht : l ≤ t) (ht' : l ≤ t') {Y : Type} (f : X → Y) :
    dist (E.read B f b l t) (E.read B f b l t') ^ 2 = B.v / 2 * ((t-t') ^ 2 * shannon f)
  reaches {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    Reaches (X := X) (t-l) (B.v / 2) (fun f => E.read B f b l t)
  product {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) {Y Z A : Type} [Alphabet Z]
      (f : X → Y) (g : Z → A) :
    E.read B (Prod.map f g) b l t =
      run (B.zip X Z) (E.read B f b l t ⊠ E.read B g b l t)
  ctrl {Y : Type} (f : X → Y) (Z : Safe m) (hn : Z.Neat)
      (key : ∀ i, Word Y (B.length i) → Equiv.Perm (Z i))
      {b l t s : ℝ} (hl : b ≤ l) (ht : l ≤ t) (hs : b ≤ s) (hst : s ≤ t) :
    run (AdmissibleGate.perm (fun i => byKey (key i ∘ words f (B.length i))))
        (E.read B f b l t ⊠ E.heat Z b s) =
      E.read B f b l t ⊠ E.heat Z b s
  plate (P Q : Cuts B.scale X) {p q : ℝ} (hp : Rate P p) (hq : Rate Q q)
      (h : ∀ i, Refines (P i).key (Q i).key) (b : ℝ) : Plate E B P Q p q b
  rate (P : Cuts B.scale X) : ∃ p, Rate P p
  compare (P Q : Cuts B.scale X) {p q : ℝ} (hp : Rate P p) (hq : Rate Q q)
      (h : Shadows B P Q)
      {b l t s : ℝ} (hl : b ≤ l) (ht : l ≤ t) (hs : l ≤ s) :
    dist (E.sample P b l t) (E.sample Q b l s) ^ 2 =
      B.v / 2 * ((t-s) ^ 2 * q + (t-l) ^ 2 * (p-q))

omit [Digit] in
class FiniteCalibration : Prop where
  audit [Digit] {ι : Type} {m : ValuedScale ι}
      {W : Safe m → Type u} [Wires W] [∀ A, MetricSpace (W A)] [IsometricGates W] [Nice W]
      (E : TemperatureCalibration W) (B : Sites m) (X : Type) [Alphabet X] :
    Registers E B X

export FiniteCalibration (audit)

end OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
