module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Steps
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Approximation
public import OAI.Combinatorics.DirectedWalk
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Polynomial

/-!
# Approximation along a loop

The approximation must track the analytic matrix product and a prescribed permutation.
The loop is chosen before the error tolerances, and the approximating program before
the phases. The starting point must approach the prescribed endpoint faster than every
fixed exponential rate on the given scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Calibration Filter Matrix Speed
open scoped Kronecker Matrix.Norms.L2Operator

variable {p : Plan} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev wireMats (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (B D n) :=
  Presentation.Mats (wireRack d ι B D n).toFrame (wireRack d ι B D n).toFrame

abbrev twistPair {f : SelectedScales p} {d : ℕ} {B}
    (tw : Twists f d ι B) (i : f.I) (s : p.P) (b : ℕ) :
    Equiv.Perm (duoRack d ι B (f.n i) b) :=
  innerPerm (wordTwist tw i s b)

abbrev idealPair (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (B) (n b : ℕ) : Equiv.Perm (duoRack d ι B n b) :=
  feedback (B n) (Calibration.Site b) (Holonomy.Ix d ι)

variable {P : Holonomy.Pole} {N : Type}

structure LocalRun (f : SelectedScales p) (w : Waist p) (d : ℕ) (B D) (R : ℝ)
    (tw : Twists f d ι B)
    (g : Pairing.Program (doubleRack d ι B D))
    (l : List (Leg N d ι)) (r : N → Node f P ι)
    (s : p.P) (i : f.I) (θ : Pairing.Phases) (a : wireMats d ι B D (f.n i)) : Prop where
  moderate : ∀ j ∈ l, Leakage.Moderate (p.sky (f.n i)) (j.matrix B D r i)
  tracks : PathCalibration.ExpApprox (p.sky (f.n i)) a
    (fun b => (l.map fun j => j.matrix B D r i b).prod) (-R)
  traces : PathCalibration.ExpClose (p.sky (f.n i)) a
    (fun b => 1 ⊗ₖ (idealPair d ι B (f.n i) b).pmat ℂ)
  run : ∀ᶠ b in cloud,
    MatrixHeight.run (f.σ i s b) (Phase.z (w.S (f.n i)) (θ b)) (g (f.n i) b).val =
      (1 ⊗ₖ (twistPair tw i s b)⁻¹.pmat ℂ) * (OAI.Analysis.BlockShear.blockDilation (a b)).val *
        (1 ⊗ₖ (twistPair tw i s b).pmat ℂ)

structure Runs (f : SelectedScales p) (w : Waist p) (d : ℕ) (B D) (R : ℝ)
    (X : Vertex P ι) (tw : Twists f d ι B)
    (g : Pairing.Program (doubleRack d ι B D))
    (o : N) (l : List (Leg N d ι))
    (s : p.P) (θ : f.I → Pairing.Phases) (r : N → Node f P ι) : Prop where
  root : (r o).ref = X.site
  fast (c : ℝ) (hc : 0 < c) : ∀ᶠ i in f.V,
    dist ((r o).site i).z (X.nominal w (f.n i) (θ i).tip).z ≤
      Real.exp (-c * p.K (f.n i))
  allowed : ∀ j ∈ l, j.Allowed r
  local_run : ∀ᶠ i in f.V, ∃ a, LocalRun f w d B D R tw g l r s i (θ i) a

class LoopApproximation : Prop where
  walk {p : Plan} {f : SelectedScales p} {P : Holonomy.Pole}
      {ι : Type} [Fintype ι] [DecidableEq ι]
      {d : ℕ} {B} {X : Vertex P ι} {tw : Twists f d ι B}
      (w : Waist p) (band : BandFits p B) (seed : Seed f d B X tw) :
    ∃ (N : Type) (o : N) (l : List (Leg N d ι)),
      OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l o o ∧
      ∀ (η : ℝ) (_ : 0 < η) (R : ℝ),
      ∃ D g, (∀ n, Modes p n η (D n)) ∧ Pairing.Usable w (doubleRack d ι B D) g ∧
        ∀ s θ, ∃ r, Runs f w d B D R X tw g o l s θ r

section

variable {d : ℕ} {f : SelectedScales p} {B} (tw : Twists f d ι B) (i : f.I) (s : p.P) (b : ℕ)

theorem idealPair_sq (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (B n b) :
    idealPair d ι B n b * idealPair d ι B n b = 1 := feedback_sq ..

theorem twistedIdeal_bijective :
    Function.Bijective (fun x => (x.1, (( (twistPair tw i s b)⁻¹ *
      idealPair d ι B (f.n i) b * twistPair tw i s b) x).1)) := by
  let T := wordTwist tw i s b
  suffices Function.Bijective
      (fun x : duoRack d ι B (f.n i) b => (x.1, -x.1 + T x.2)) by
    simp only [Equiv.Perm.mul_apply, idealPair, feedback_apply]
    exact this
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun y => (y.1, T.symm (y.1 + y.2)), fun x => by simp, fun y => by simp⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
