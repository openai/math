module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BandCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInput
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.VisibilityBounds


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates Filter
open scoped UpperHalfPlane MatrixGroups Alphabet

open Arena Topology

section

variable [Digit] {A : Arena}

def plume (a : ComplexState A .unit Unit) (τ : ℍ) (n : ℕ) : A (box Duo n) :=
  (eclipse a τ).rho n

/-- Invitation to the recognition estimate: lower cap, bounded uniform excess over √r,
bounded phase tests. -/
structure ActivationEstimate (m : Meter A) (k C : ℝ) (F : ℝ → ℝ) (τ : ℍ)
    {n} (x : A (box Duo n)) : Prop where
  lower : Lower 0 x
  close : dist x ((radial n).step A .unit 0) ≤ √(Real.log k) + C
  quiet (d) : m.Quiet 1 x (ask (pairQ τ)) d (F d)

/-- Center in the coordinates of such bands. -/
def star (A : Arena) {n} {l : Level} [Alphabet l.S] (e : box Duo n ≃ l.S)
    {τ β k R b} (v : Voyage τ β k R (l.starts b τ)) : A (box Duo n) :=
  run e.symm (receipt A v)

def payment {n} (k : ℝ) (x : A (box Duo n)) :=
  dist x ((radial n).step A .unit 0) ^ 2 / Real.log k

/-- Quantitative criteria: optimality for payment, and passing. -/
structure ActivationError (m : Meter A) (k d ε : ℝ) (τ : ℍ)
    {n} (x : A (box Duo n)) : Prop where
  optimal : |payment k x - 1| ≤ ε
  tests : m.Quiet 1 x (ask (pairQ τ)) d (ε * √(Real.log k))
  lower : Lower 0 x

end

section

variable [Digit] {α : Type} {A : α → Arena}

structure AsymptoticActivation (f : Filter α) (k : α → ℝ) (m : ∀ i, Meter (A i))
    (a : ∀ i, ComplexState (A i) .unit Unit) : Prop where
  showtime (K : Set ℍ) (hK : IsCompact K) (C : ℝ) (F : ℝ → ℝ) (d ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f, ∀ᶠ n in atTop, ∀ τ ∈ K,
      ActivationError (m i) (k i) d ε τ (plume (a i) τ n) ∧
      ∀ x : A i (box Duo n), ActivationEstimate (m i) (k i) C F τ x →
        ActivationError (m i) (k i) d ε τ x ∧
        dist x (plume (a i) τ n) ^ 2 ≤ ε * Real.log (k i)
  tickets (K : Set ℍ) (hK : IsCompact K) (B : Set (Plane ℝ)) (hB : IsCompact B)
      (L : ℝ) (hL : 1 ≤ L) :
    ∃ C F, ∀ (P : ℕ) (l : Level) [Alphabet l.S] (n), Range P l n n →
      ∀ k', RadixGauge L k' P →
      ∀ᶠ R in atTop, ∀ i, k i = k' →
        ∀ τ ∈ K, ∀ β ∈ B, ∀ b, ∀ e : box Duo n ≃ l.S,
          DigitCoordinates P l (.radius n) e →
          ∀ v : Voyage τ β (k i) R (l.starts b τ),
          ActivationEstimate (m i) (k i) C F τ (star (A i) e v)

/--
Minimality and identification at this same test.
Can use sequence-, ultrafilter-, or general-filter full band convention.
At an index, tag and system can vary, as long as organized as full-band family.
-/
def Recognition (f : Filter α) (k : α → ℝ) (m : ∀ i, Meter (A i))
    (a : ∀ i, ComplexState (A i) .unit Unit) : Prop :=
  ∀ {β : Type} (g : Filter β) (j : β → α) (n : β → ℕ),
    Tendsto (fun i => (j i, n i)) g (full f) →
    ∀ (K : Set ℍ), IsCompact K →
    ∀ τ : β → ℍ, (∀ᶠ i in g, τ i ∈ K) →
      let w := k ∘ j
      let z := fun i => ask (pairQ (τ i)) (B := radial (n i))
      let y := fun i => plume (a (j i)) (τ i) (n i)
      Pass g w id (fun i => m (j i)) 1 y z ∧
      Tendsto (fun i => payment (w i) (y i)) g (𝓝 1) ∧
      ∀ x : ∀ i, A (j i) (box Duo (n i)), (∀ᶠ i in g, Lower 0 (x i)) →
        Pass g w w (fun i => m (j i)) 1 x z →
        Floor g 1 (fun i => payment (w i) (x i)) ∧
        (Tendsto (fun i => payment (w i) (x i)) g (𝓝 1) →
          Tendsto (fun i => dist (x i) (y i) / √(Real.log (w i))) g (𝓝 0))

end

class ActivationFrameLaws : Prop where
  frame : ∃ c : ℍ → ℂ, Continuous c ∧
    Continuous (fun τ : ℍ => scene Unit τ.toSL2R) ∧
    ∀ τ, c τ ≠ 0 ∧
      ∀ x, pairQ τ x = c τ * CuspComparison.frame plusQ (scene Unit τ.toSL2R) x
  absorb [Digit] {A : Arena} {m : Meter A}
      {X : Type} {x : A X} {u : ℝ} {z : X → ℂ}
      {d D C : ℝ} (h : m.Quiet u x z D C) (c : ℂ) (hd : ‖c‖ * d ≤ D) :
    m.Quiet u x (fun i => c * z i) d C
  lights [Digit] {α : Type} {A : α → Arena}
      [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
      {f : Filter α} {k : α → ℝ} {m : ∀ i, Meter (A i)}
      {v} (h : AsymptoticMeasurements f k m) (s : ControlledSeed f k m .unit plusQ v) :
    AsymptoticActivation f k m (fun i => StateSpace.complexMaxwell .unit (v i)) ∧
    Recognition f k m (fun i => StateSpace.complexMaxwell .unit (v i))

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon
