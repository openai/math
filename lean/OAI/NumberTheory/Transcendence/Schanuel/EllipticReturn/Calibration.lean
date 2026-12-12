module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Tile
public import OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Tangent
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds

/-!
# Elliptic calibration

For each action of the deck group on labels, the test function Δ controls
displacement by a fixed monodromy. It is small for families compatible
with elliptic transport. The same parameters are used at every scale k.
The bound on Δ scales by √(log k), whereas its Lipschitz constant is 10.
-/

@[expose] public section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open CAT Circuit Return
open scoped unitInterval MatrixGroups

/-- Universal parameters. -/
structure Rules where
  /-- Tile adjustments allowed -/
  S : Set SL(2, ℤ)
  finite : S.Finite
  one_mem : 1 ∈ S
  /-- Admissibility for H Y δ -/
  geom : ℝ → ℝ → ℝ → Prop
  geom_freq : ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L * H, geom H Y δ
  returns {H Y δ : ℝ} : geom H Y δ → ∀ a b : CompactRegion, ∃ p, Nonempty (TileReturn S H Y δ a b p)
  /-- Loss constant -/
  C : ℝ
  C_pos : 0 < C
  /-- Rate relation on η t T B y ζ ε. -/
  rate : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  rate_exists : ∀ η > 0, ∃ y > 0, ∀ t > 0, ∃ ζ > 0,
    ∀ T > 0, ∀ B > 0, ∃ ε > 0, rate η t T B y ζ ε

variable {A : StateSpace} {X : Type}

/-- A class of tests with useful stability properties. -/
structure Probe {G : Type} [Group G] (ρ : G →* Equiv.Perm X) (Δ : A X → ℝ) : Prop where
  nonneg (x : A X) : 0 ≤ Δ x
  lip (x y : A X) : |Δ x - Δ y| ≤ 10 * dist x y
  chord_le (x y : A X) (t : I) : Δ (chord x y t) ≤ max (Δ x) (Δ y)
  w_le (f : C(Circle, A X)) (b : ℝ) : (∀ z, Δ (f z) ≤ b) → Δ (wCenter f) ≤ b
  invariant (e : Equiv.Perm X) (h : ∀ γ, Commute e (ρ γ)) (x : A X) : Δ (run e x) = Δ x

variable [A.Buffered] [Alphabet X]

/-- A probe for detecting movement by `M`. -/
structure Spinning (ρ : Deck →* Equiv.Perm X) (Δ : A X → ℝ) : Prop
    extends Probe ρ Δ where
  spin (x : A X) (hx : VanishingTail x (A.anchor X 1)) :
    LengthTransfer.TangentBound (A.anchor X 1) x (ρ M) (3 * Δ x)

/-- Conditions on a family for calibration. -/
structure Prepared (R : Rules) (k H Y δ η t T B y ζ ε : ℝ)
    (ρ : Deck →* Equiv.Perm X) (f : CompactRegion → A X) : Prop where
  rate : R.rate η t T B y ζ ε
  small : δ < ε
  end_eq : f regionTranslate = run (ρ M) (f regionI)
  bounded (a : CompactRegion) : dist (f a) (A.anchor X 1) < B * √(Real.log k)
  fee (a : CompactRegion) : tailNorm (f a) (A.anchor X 1) (t * √(Real.log k)) < y * √(Real.log k)
  fee' (a : CompactRegion) : tailNorm (f a) (A.anchor X 1) (T * √(Real.log k)) < ζ * √(Real.log k)
  move (a b : CompactRegion) (p : BoundaryRotation Deck) : TileReturn R.S H Y δ a b p →
    dist (p.run (fun γ => run (ρ γ)) (f a)) (f b) < ε * √(Real.log k)

/-- A probe with calibration property. -/
structure CalibratedProbe (R : Rules) (k H Y δ η : ℝ)
    (ρ : Deck →* Equiv.Perm X) (Δ : A X → ℝ) : Prop extends Spinning ρ Δ where
  calibrate {t T B y ζ ε : ℝ} (f : CompactRegion → A X) :
    Prepared R k H Y δ η t T B y ζ ε ρ f → Δ (f regionI) ≤ R.C * η * √(Real.log k)

/-- Existence of a calibrated probe for every action on the labels. -/
def HasCalibration (R : Rules) (A : StateSpace) (k : ℝ) [A.Buffered] : Prop :=
  ∀ H Y δ : ℝ, R.geom H Y δ → ∀ η > 0,
  ∀ (X : Type) [Alphabet X] (ρ : Deck →* Equiv.Perm X),
  ∃ Δ : A X → ℝ, CalibratedProbe R k H Y δ η ρ Δ

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
