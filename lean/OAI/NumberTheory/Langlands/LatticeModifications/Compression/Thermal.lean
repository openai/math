module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Box
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.TensPi

/-!
# Thermal states

Definitions (`heat:thermal`, `heat:smooth`). We define the average by
nearest-point projection to the upper cap. We'll prove the controller
barycenter characterization.

Only nonnegative durations are intended.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {H : Geo finiteKit}

/-- Thermal averaging: project to the upper cap. -/
def average (A : ALab finiteKit) (T : ℝ) (x : State H A.lab) : State H A.lab :=
  Classical.epsilon fun y => High (.reg A) y T ∧ ∀ z, High (.reg A) z T → dist x y ≤ dist x z

variable (H : Geo finiteKit)

/-- Ordinary thermal on one axis. -/
def Cell.thermal (c : Cell) (T : ℝ) : State H c.noise.lab :=
  average c.noise T (push c.read.symm (anchor H _ T ⊗ₑ 0))

variable {ι : Type} [Fintype ι] {M : Lab finiteKit}

/-- Product thermal. -/
def Box.thermal (b : Box ι) (T : ℝ) : State H b.noise.lab :=
  tensPi (Lab.Parts.fpi fun i => (b i).noise.lab) (fun i => (b i).thermal H T)

def Scale.α (s : Scale) : ℝ := 1 / (s.q.val : ℝ)^2

/-- Smoothing by taking a fixed point in a single state space. -/
def blend {H : Geo finiteKit} {A : Lab finiteKit}
    (e : A.Gate A) (α : ℝ) (x : State H A) : State H A :=
  Classical.epsilon fun y =>
    y = interp (interp (push e y) (push e.symm y) (1/2)) x α

/-- Single positive step on a cell. -/
def Cell.step (c : Cell) (s : Scale) : c.Noise :=
  Fin.ofNat _ (c.depth.val / (s.d.val * s.q.val))

open Classical in
def Box.step (b : Box ι) (s : Smooth ι M) (v : M) : b.Noise :=
  fun i => if i = s.axis then s.sign v • (b i).step s.scale else 0

/-- Signed steps along the smooth axis. -/
def Box.shift (b : Box ι) (s : Smooth ι M) (j : ℤ) :
    Lab.Gate (b.noise.lab.prod M) (b.noise.lab.prod M) where
  toEquiv := {
    toFun x := (x.1 + j • b.step s x.2, x.2)
    invFun x := (x.1 - j • b.step s x.2, x.2)
    left_inv _ := Prod.ext (add_sub_cancel_right ..) rfl
    right_inv _ := Prod.ext (sub_add_cancel ..) rfl
  }
  isMap' := True.intro

/-- Thermal with optional smoothing. -/
def Box.state (b : Box ι) (s : Option (Smooth ι M)) (T : ℝ) :
    State H (b.noise.lab.prod M) :=
  let x := b.thermal H T ⊗ₑ (0 : State H M)
  match s with
  | none => x
  | some s => blend (b.shift s 1) s.scale.α x

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
