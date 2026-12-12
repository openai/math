module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformOptima
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Perturbation

/-! # Passing for projected activations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

section
variable [Digit]

open StateSpace

/-- A visibility bound for both activations, uniform across systems. -/
structure Radius (t : Therm) (b : Bond) : Prop where
  real {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ} (hk : 1 ≤ k)
    {x : DepthState A Unit k} (hx : Heats t x) :
    (glow t x).Close b k ∧ (glow t x).Tails b .high 0
  pair {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ} (hk : 1 ≤ k)
    {x : DepthState A Duo k} (hx : Heats t x) :
    (complexMaxwell t x).Close b k ∧ (complexMaxwell t x).Tails b .high 0

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Uniformity across all seeds with common error C at every k. -/
def Uniform (q : Query ι) (r : Lights ι) : Prop :=
  ∀ (t : Therm) (toll : ℝ → ℝ) (C : ℝ)
    (S : Set (Matrix ι ι ℝ)), IsCompact S → (∀ g ∈ S, |g.det| = 1) →
    ∃ (D : ℝ) (b : ℝ → ℝ),
    ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {m : Meter A}
      {k : ℝ} (_ : m.Laws k toll)
      {v : DepthState A ι k} (_ : Seed m t k q v C),
      let a := bulb t r v
      a.length ≤ t.width * Real.log k + D ∧
      (∀ g ∈ S, dist (a.act g).val (AmbientSpace.step A t ι 0) ≤
        t.width * √(Real.log k) + D) ∧
      ∀ d : ℝ, ∀ᶠ n in atTop,
        ∀ g ∈ S, m.Quiet t.u ((a.act g).rho n) (ask (frame q g)) d (b d)

/-- All laws and a common uniform toll across indices. -/
structure AsymptoticMeasurements {α : Type} {A : α → Arena} [∀ i, (A i).Fold]
    (l : Filter α) (k : α → ℝ) (m : ∀ i, Meter (A i)) : Prop where
  grows : Tendsto k l atTop
  laws : ∃ toll, ∀ i, (m i).Laws (k i) toll

/-- Family conclusions. -/
structure UniformQueryBounds {α : Type} {A : α → Arena} [∀ i, (A i).Fold]
    (l : Filter α) (k : α → ℝ) (m : ∀ i, Meter (A i)) (t : Therm) : Prop where
  real {v} (h : ControlledSeed l k m t reQ v) :
    let a := fun i => glow t (v i)
    Shines l k m reQ v a ∧ (∀ i, (a i).RMaxwell) ∧
      (0 < t.width → SmallPerturbations l k a)
  complex {v} (h : ControlledSeed l k m t plusQ v) :
    let a := fun i => complexMaxwell t (v i)
    let y := fun i => (a i).conj
    Shines l k m plusQ v a ∧ (∀ i, (a i).Maxwell) ∧ (∀ i, (y i).Maxwell) ∧
      radialPass l k m t (fun i n => (y i).rho n) (fun _ _ => minusQ)

/-- Activation estimates, rotation, frame change; also detection of tiny shears.
F.12, F.13, F.15 of *Arithmetic estimates*. -/
structure LocalPriceLaws : Prop where
  bounds (t : Therm) : ∃ b, Radius t b
  frame_one {ι : Type} [Fintype ι] [DecidableEq ι] (q : Query ι) :
    frame q 1 = q
  uniform : Uniform reQ (realPrefixActions Unit)
  uniformC : Uniform plusQ (complexPrefixActions Unit)
  applies {α : Type} {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
      {l : Filter α} {k : α → ℝ} {m : ∀ i, Meter (A i)} (h : AsymptoticMeasurements l k m)
      (t : Therm) : UniformQueryBounds l k m t

end

/-- Activation shine laws for any radix. -/
def Glow : Prop := ∀ [Digit], LocalPriceLaws

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
