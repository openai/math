module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Realization
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Scale
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Relabeling
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Basic

/-!
# Measurement systems for specialization

A system uses a common exponent and radius for finitely many measurements. Its boundary
condition relates the measured initial profiles after arithmetic transport. In
`SystemExistence`, the positive lower bound on the active contribution is uniform in the
degree cutoff. See §§M4 and K of the Schanuel manuscript.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration MovingFlags DiskDiagram Growth Matrix

section
variable [StateSpace.Facts]

structure MeasurementSystem (p : Plan) (N : ℕ) (δ : ℝ) where
  f : SelectedScales p
  arenas : f.I → p.P → StateSpace
  R : ℕ
  w : Waist p
  m (v : p.P) :
    Measurement ((f.venue arenas).batch v) (ramp f) (special f w) N R δ
  pp : SampleRelation (f.venue arenas) (f.lens w)

namespace MeasurementSystem

variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)

abbrev venue := s.f.venue s.arenas

abbrev K := ramp s.f
abbrev S := special s.f s.w
abbrev b := band p s.R

abbrev wire (I : Type) [Finite I] : Wire s.venue where
  carrier k := ComplexDigits (s.b k) I
  narrow := by
    obtain ⟨c, h⟩ := (fitsBand p s.R).width_bound I
    exact ⟨c, (s.f.eventually h).mono fun i hi =>
      (inv_mul_le_iff₀' (p.log_K_pos _)).mpr hi⟩

abbrev batch := s.venue.batch
abbrev lens := s.f.lens s.w
abbrev Tests := s.lens.Tests p.P

/-- The transports we will use from the reference labels. They depend
on the foam row and slot, but are *fixed* during disk interpolation. -/
abbrev Transport (I : Type) [Fintype I] [DecidableEq I] :=
  p.P → s.f.I → GL I ℤ_[2]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Relabeling back to reference. -/
abbrev route (v : p.P) (T : s.Transport I) (i : s.f.I) :
    (s.wire I).lab i ≃ (s.wire I).lab i :=
  (returning _ (T v i)).toEquiv

/-- Display a profile on the measured objects; includes the relabeling. -/
def display (v : p.P) (T : s.Transport I) (x : Profile s.f.V I) :
    LimitState (s.batch v) (s.wire I).lab :=
  LimitState.relabel (s.route v T) ((s.m v).x x)

open Holonomy PathTransport

/-- PathTransport twist for a given transport on a path seed. -/
abbrev twist {d : ℕ} (T : s.Transport (Ix d I)) : Twists s.f d I s.b :=
  fun i v => ComplexDigits.pDual _ (T v i)

/-- The seed boundary profile before freezing its dormant flag. -/
abbrev sight {P : Pole} (X : Vertex P I) (d : ℕ) (q : s.f.I → Phase) :=
  PathProfiles.day s.f.V d (fun i => X.nominal s.w (s.f.n i) (q i))

/-- Availability of displayed seeds. -/
def Prime : Prop :=
  ∀ {P : Pole} {I : Type} [Fintype I] [DecidableEq I]
    (X : Vertex P I) (d : ℕ) (_ : ∀ j : Ix d I, deg j ≤ N)
    (T : s.Transport (Ix d I)),
    Seed s.f d s.b X (s.twist T) →
    s.pp.boundary.Related (s.wire _) (fun x => s.display x.1 T (s.sight X d x.2))

end MeasurementSystem

end

/-- We may choose `good` before any other parameters. From a reserve
exponent `β`, obtain a degree-independent activity bound. Given a
plan with sufficient slack and good laws, obtain a primed schedule up
to any desired degree. -/
def SystemExistence : Prop :=
  ∀ [StateSpace.Facts], ∃ good : Places.Law → Prop, Places.Adjustable good ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : Plan), 1 - p.a < β → (∀ n, good (p.μ n)) →
        ∀ N, ∃ s : MeasurementSystem p N δ, s.Prime

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
