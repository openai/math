module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Rig

/-!
# Rectangular Taylor gates and the section attached to a mode packet

*Arithmetic estimates* H.4/K.3 and *p-adic Schanuel* §9. TR definitions.

All matrices act on columns at left. A packet of length d with
labels U has coordinates indexed by U × Fin d (modes 0,…,d−1); we
identify it with the list of polynomials given by its coefficients
in increasing degree order. We use universal columns: i.e. the input
is each elementary packet in turn. Other packets are read by linearity.

Related: OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets with additive coordinate, square frame,
single truncation length; OAI.NumberTheory.Transcendence.Schanuel.Leakage/Aer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open Matrix PowerSeries
open scoped Kronecker

section Algebra

variable {U V L K R : Type*} [CommRing R]

/-- Acts only on modes. -/
def onModes (U : Type*) [DecidableEq U] (M : Matrix L K R) : Matrix (U × L) (U × K) R :=
  (1 : Matrix U U R) ⊗ₖ M

def stretch (d : ℕ) (t : R) : Matrix (Fin d) (Fin d) R :=
  diagonal fun i => t ^ i.val

/-- Change of variable `δ + t z` on polynomials, then truncate to m. -/
def turn (m d : ℕ) (δ t : R) : Matrix (Fin m) (Fin d) R :=
  stretch m t * translateMat m d δ

/-- Jet multiplication; treating the result as a polynomial, change
variable; then jet multiplication. -/
def weave [Fintype V] [DecidableEq V] (d m : ℕ) (δ t : R)
    (A : Matrix V U R⟦X⟧) (B : Matrix U V R⟦X⟧) :
    Matrix (U × Fin m) (U × Fin d) R :=
  jetMat m B * onModes V (turn m d δ t) * jetMat d A

end Algebra

variable {U V : Type}

/-- Taylor matrix at zero. Cf. `OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets.expansion`. -/
def expansion (f : ℂ → Matrix U V ℂ) : Matrix U V ℂ⟦X⟧ :=
  of fun i j => taylorSeries 0 (fun z => f z i j)

def peel (m : ℕ) (f : ℂ → Matrix U V ℂ) : Matrix (U × Fin m) V ℂ :=
  jetCols m (expansion f)

/-- Evaluate a packet. Cf. `OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets.monomialRow`. -/
def hor (U : Type) [DecidableEq U] (d : ℕ) (z : ℂ) : Matrix U (U × Fin d) ℂ :=
  of fun i j => z ^ j.2.val * (1 : Matrix U U ℂ) i j.1

/-- Multiply a packet by A, truncate and evaluate the resulting packet. -/
def dye [Fintype V] [DecidableEq V] (d : ℕ) (A : Matrix V U ℂ⟦X⟧) (z : ℂ) :
    Matrix V (U × Fin d) ℂ :=
  hor V d z * jetMat d A

open TopologicalSpace SurfaceMetric

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω} (r : Roof p)

def slip (x y : r.T) : ℂ := (r.b y).val - (r.b x).val

/-- Taylor jet in local coordinate (`slip` divided by s when s ≠ 0). -/
def strip (x : r.T) (s : ℂ) (m : ℕ) (F : r.T → Matrix U V ℂ) :
    Matrix (U × Fin m) V ℂ :=
  jetCols m (ink r x s F)

variable [Fintype V] [DecidableEq V]
  (x : r.T) (s : ℂ) (d : ℕ) (y : r.T) (t : ℂ) (m : ℕ)
  (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ)

/-- Positive section, extending input jet at x at scale s. -/
def canvas (w : r.T) : Matrix U (U × Fin d) ℂ :=
  F w * dye d (ink r x s G) (slip r x w / s)

/-- Divide to get a negative section, with prescribed principal part. -/
def umbra (w : r.T) : Matrix U (U × Fin d) ℂ :=
  ((slip r x w / s)^d)⁻¹ • canvas r x s d F G w

/-- Rectangular gate, giving the output jet (of the positive section)
at y at scale t. -/
def tack : Matrix (U × Fin m) (U × Fin d) ℂ :=
  weave d m (slip r x y / s) (t/s) (ink r x s G) (ink r y t F)

/-- Output jet for the negative section. -/
def tunnel : Matrix (U × Fin m) (U × Fin d) ℂ :=
  strip r y t m (umbra r x s d F G)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
