module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.InitialDepth

/-! # Activation conclusions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Full-band convention on the radial bands: eventual statements are eventual
outside, then eventual as the band grows. -/
abbrev full {α : Type} (l : Filter α) : Filter (α × ℕ) :=
  l.curry atTop

variable {α : Type}
variable {A : α → Arena} {t : Therm}
variable (l : Filter α) (k : α → ℝ)
variable (m : ∀ i, Meter (A i))

/-- Data for any activation. The asymptotic conditions in Seed
are only needed eventually; use the Maxwell prescription at every
index (with the reading hull condition). -/
structure ControlledSeed (t : Therm) (q : Query ι) (v : ∀ i, DepthState (A i) ι (k i)) : Prop where
  heats (i : α) : Heats t (v i)
  bounded : ∃ C : ℝ, ∀ᶠ i in l, Seed (m i) t (k i) q (v i) C

/-- Full-band passing. -/
abbrev radialPass (t : Therm) (a : ∀ (i : α) (n : ℕ), A i (box ι n))
    (q : α → ℕ → Query ι) : Prop :=
  Pass (full l) (fun p => k p.1) id (fun p => m p.1) t.u
    (fun p => a p.1 p.2) (fun p => ask (q p.1 p.2))

/-- Passing with cost attaining the phase lower bound. -/
structure Optimum (t : Therm) (q : Query ι)
    (a : ∀ (i : α) (n : ℕ), A i (box ι n)) : Prop where
  lower : ∀ᶠ p in full l, Lower t.l (a p.1 p.2)
  pass : radialPass l k m t a (fun _ _ => q)
  distance :
    Tendsto (fun p => dist (a p.1 p.2) ((radial p.2).step (A p.1) t 0) ^ 2 / Real.log (k p.1))
      (full l) (𝓝 (t.width ^ 2))

/-- Activation estimates. -/
structure Bright (q : Query ι)
    (v : ∀ i, DepthState (A i) ι (k i)) (a : ∀ i, StateSpace (A i) t ι) : Prop where
  visibility : ∃ b : Bond, ∀ i, (a i).Close b (depth (k i) + (1 : ℝ)) ∧ (a i).Tails b .high 0
  bounds : ∃ C : ℝ, ∀ᶠ i in l,
    (a i).length ≤ t.width * Real.log (k i) + C ∧
    dist (a i).val (AmbientSpace.step (A i) t ι 0) ≤ t.width * √(Real.log (k i)) + C
  quiet (d : ℝ) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ᶠ n in atTop, (m i).Quiet t.u ((a i).rho n) (ask q) d C
  optimum : Optimum l k m t q (fun i n => (a i).rho n)
  optimum_v : Optimum l k m t q (fun i n => raw t (v i) n)
  near :
    Tendsto (fun i => dist (a i).val (AmbientSpace.embed t (v i)) / √(Real.log (k i))) l (𝓝 0)

/-- Uniformity for a compact family of frames. -/
structure Wide (q : Query ι)
    (a : ∀ i, StateSpace (A i) t ι) (S : Set (Matrix ι ι ℝ)) : Prop where
  dist_bound :
    ∃ C, ∀ᶠ i in l, ∀ h ∈ S, dist ((a i).act h).val (AmbientSpace.step (A i) t ι 0) ≤
      t.width * √(Real.log (k i)) + C
  quiet (d : ℝ) :
    ∃ C, ∀ᶠ i in l, ∀ᶠ n in atTop, ∀ h ∈ S,
      (m i).Quiet t.u (((a i).act h).rho n) (ask (frame q h)) d C
  pass (h : α → ℕ → Matrix ι ι ℝ) :
    (∀ᶠ p in full l, h p.1 p.2 ∈ S) →
    radialPass l k m t (fun i n => ((a i).act (h i n)).rho n) (fun i n => frame q (h i n))

/-- Full estimates including uniform frame change. -/
def Shines (q : Query ι)
    (v : ∀ i, DepthState (A i) ι (k i)) (a : ∀ i, StateSpace (A i) t ι) : Prop :=
  Bright l k m q v a ∧
    ∀ S, IsCompact S → (∀ h ∈ S, |h.det| = 1) → Wide l k m q a S

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
