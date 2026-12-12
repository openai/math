module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeTateTwist
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLineLift
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ArithmeticLineVariation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonFamily
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Detector seeds on punctured lines

A detector is a punctured-line variation admitting a polarized lift.
It realizes an integral embedding of a Tate twist of the original
system. The germ of the central Hodge filtration detects scalar
operators on a specified subspace.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter Topology OAI.Analysis.Nash
open scoped Matrix.Norms.Elementwise

variable {ι n : Type} [Fintype ι] [DecidableEq n] [Fintype n] {U : Set (ι → ℂ)}

def twistEtaleAction (q : ℕ) (deck : GalC → GL n ℤ_[2]) (σ : GalC) : GL n ℤ_[2] :=
  (cyclotomicCharacter ℂ 2 σ ^ q) • deck σ

/-- Coordinates for transverse parameters plus the line parameter. -/
def withLineCoordinate (x : ι → ℂ) (z : ℂ) : Option ι → ℂ := fun i => i.elim z x

/-- Criterion on a filtration germ: high rows surject under restriction;
rows in low meet to zero; an operator from high to low can only act
as a scalar on D. -/
structure DetectsRows {e : Type} [Fintype e]
    (F : ℂ → ℤ → Submodule ℂ (e → ℂ))
    (m : ℕ) (i : Matrix e n ℂ)
    (κ : ℕ) (D : Submodule ℂ (e → ℂ)) : Prop where
  sandwich : ∀ᶠ z in 𝓝 0,
    dotPerp (F z (-κ - m)) ≤ D ∧ D ≤ dotPerp (F z (1-κ))
  surj (v) : ∃ w ∈ dotPerp (F 0 (-κ - m)), w ᵥ* i = v
  sep (v) : (∀ᶠ z in 𝓝 0, v ∈ dotPerp (F z (-κ))) → v = 0
  detect (M : Matrix e e ℂ) :
    (∀ᶠ z in 𝓝 0, ∀ v ∈ dotPerp (F z (-κ - m)), v ᵥ* M ∈ dotPerp (F z (-κ))) →
    ∃ c : ℂ, ∀ v ∈ D, v ᵥ* M = c • v

structure DetectorSeed (x : ι → ℂ) (P : ComparisonFamily U n) (et : (ι → ℂ) → GalC → GL n ℤ_[2])
    (m : ℕ) where
  e : Type
  [de : DecidableEq e]
  [fe : Fintype e]
  B : PuncturedLineFamily x
  sub : B.U ⊆ U
  S : ArithmeticLineVariation B e
  warm : S.toPuncturedLineVariation.HasPolarizedLift
  U' : Set (Option ι → ℂ)
  center : withLineCoordinate x 0 ∈ U'
  E : ComparisonFamily U' e
  good : E.IsAnalytic
  horiz : ∀ᶠ z in 𝓝 (withLineCoordinate x 0), MumfordTate.H.VHS.Horizontal (fun w => hodgeF (E.hodgeAction w)) z
  agrees : ∀ᶠ z in 𝓝 (x, (0:ℂ)),
    E.hodgeAction (withLineCoordinate z.1 z.2) = S.hod z.1 (Path.segment 0 z.2).toContinuousMap
  q : ℕ
  i : Matrix e n ℤ
  i_inj : Function.Injective (i.map (Int.castRingHom ℂ)).mulVec
  i_hod (y) : y ∈ B.U → ∀ t,
    i.map (Int.castRingHom ℂ) * (twistHodgeAction q (P.hodgeAction y) t).val =
      (S.hod y 0 t).val * i.map (Int.castRingHom ℂ)
  i_et (y) (σ : GalC) : y ∈ B.U → σ ∘ y ∈ B.U →
    (∀ f ∈ S.aux, σ (f y) = f (σ ∘ y)) →
    i.map (Int.castRingHom ℤ_[2]) * (twistEtaleAction q (et y) σ).val =
      (S.deck y σ).val * i.map (Int.castRingHom ℤ_[2])
  i_nash : ∃ c : ℂ, c ≠ 0 ∧ NashAt x (fun y =>
    c • (E.comparisonMatrix (withLineCoordinate y 0) * i.map (Int.castRingHom ℂ) * (P.comparisonMatrix y)⁻¹))
  detects : ∃ κ D, DetectsRows (fun z => hodgeF (E.hodgeAction (withLineCoordinate x z)))
    m (i.map (Int.castRingHom ℂ)) κ D

attribute [instance] DetectorSeed.de DetectorSeed.fe

def HasDetectorSeeds (x : ι → ℂ) (P : ComparisonFamily U n) (et : (ι → ℂ) → GalC → GL n ℤ_[2]) : Prop :=
  ∀ m N : ℕ, ∃ s : DetectorSeed x P et m, N ≤ s.q

end OAI.NumberTheory.Transcendence.IteratedPeriods
