module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Coordinates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.EndomorphismGroup
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.Radix
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Permutation representations for torus paths

A family of permutation representations of the auxiliary general linear
groups acts on a family of register products. The action on the factor that
records the mode of the Fourier frame is trivial. Endomorphisms of the
resulting registers supply the transports for individual path steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Matrix
open OAI.NumberTheory.Transcendence.Schanuel.Calibration

/-- Positive dimensions for the Fourier mode registers at each pair of indices. -/
structure WidthProfile where
  width : ℕ → ℕ → ℕ
  [ne (m b) : NeZero (width m b)]

attribute [instance] WidthProfile.ne

abbrev WidthProfile.rack (w : WidthProfile) : Rack :=
  fun m => Window.rack (w.width m)

open Filter in
/-- An eventual upper bound on the scaled width of the Fourier mode register. -/
def WidthProfile.ScaleBounded {p : ℕ} [Fact p.Prime] (w : WidthProfile)
    (j : CalibrationProblem p) : Prop :=
  ∀ᶠ m in j.d.U, ∀ᶠ b in cloud, j.plan.t m b * w.width m b ≤ 2 / j.plan.K m ^ 5

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

/-- Permutation representations of the auxiliary general linear groups. -/
structure PermutationRepresentation (s : MeasurementStage j) (L : ℕ)
    (sh : Polylogarithm.Shape) where
  X : Rack
  act (m b : ℕ) : GL sh.Wire (MatrixModels.R L (s.bits m)) →* Equiv.Perm (X m b)

namespace PermutationRepresentation
variable {s : MeasurementStage j} {L : ℕ} {sh : Polylogarithm.Shape}
  (v : PermutationRepresentation s L sh) (w : WidthProfile)

abbrev productRack : Rack := w.rack.prod v.X

abbrev register (m) := (v.productRack w).post j.plan m
abbrev endomorphisms (i : s.f.I) := v.register w (s.f.n i) ⇝ v.register w (s.f.n i)

def prodAction (m b) :
    GL sh.Wire (MatrixModels.R L (s.bits m)) →* Equiv.Perm (v.productRack w m b) where
  toFun g := (Equiv.refl _).prodCongr (v.act m b g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def toEndomorphisms (i) : GL sh.Wire (MatrixModels.R L (s.band i)) →* v.endomorphisms w i where
  toFun g := MatrixIso.perm (fun b => v.prodAction w (s.f.n i) b g)
  map_one' := by simp only [map_one]; exact MatrixIso.perm_idG.symm
  map_mul' g h := by
    simp only [map_mul, mul_eq_seq]
    exact (MatrixIso.perm_seq ..).symm

lemma toEndomorphisms_eq_perm (i g) :
    v.toEndomorphisms w i g = MatrixIso.perm (fun b => v.prodAction w (s.f.n i) b g) := rfl

lemma toEndomorphisms_eq_parallel (i g) :
    v.toEndomorphisms w i g = (idG : w.rack.post j.plan (s.f.n i) ⇝ _) ⨷
      MatrixIso.perm (fun b => v.act (s.f.n i) b g) := by
  rw [MatrixIso.perm_idG, MatrixIso.perm_par]
  rfl

end PermutationRepresentation

variable {s : MeasurementStage j} {L : ℕ} {sh : Polylogarithm.Shape}

/-- A family of matrix endomorphisms indexed by the steps of a torus path. -/
structure TransportFamily (v : PermutationRepresentation s L sh) (w : WidthProfile) where
  leg (arc : Bool) (i : s.f.I) : PathStep sh.Q → v.endomorphisms w i

namespace TransportFamily

variable {v : PermutationRepresentation s L sh} {w : WidthProfile} (g : TransportFamily v w)

/-- Transport through the removal of `V`. -/
def prefixTransport (arc : Bool) (i : s.f.I) : v.endomorphisms w i :=
  TorusPaths.prefixProduct (g.leg arc i)

/-- Transport for the removal of `W` on the arc. -/
def last (i : s.f.I) : v.endomorphisms w i :=
  g.leg true i .w

/-- Total transport, including the removal of `W` on the arc. -/
def total (arc : Bool) (i : s.f.I) : v.endomorphisms w i :=
  if arc then g.last i * g.prefixTransport arc i else g.prefixTransport arc i

end TransportFamily

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
