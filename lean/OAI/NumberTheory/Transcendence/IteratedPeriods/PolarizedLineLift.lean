module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLineVariation
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

/-!
# Polarized lifts of punctured-line variations

A nilpotent orbit with a polarized filtration provides geometric
control of a subquotient along the punctured lines.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MumfordTate.H MumfordTate.Spec Matrix Filter Topology

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable {x : ι → ℂ} {B : PuncturedLineFamily x}

def PuncturedLineFamily.shallow (B : PuncturedLineFamily x) (y : ι → ℂ) (r : ℝ) (t : ℂ) : Prop :=
  ‖t‖ ≤ Real.exp r ∧ ∀ a, Real.exp (-r) ≤ ‖t - B.pole y a‖


def Antipodal (B : Pairing n) (w : ℤ) (F : Filtration n) : Prop :=
  B.Positive F ∧ ∀ p (v : n → ℂ), star v ∈ F (w - p + 1) ↔ ∀ u ∈ F p, B.h u v = 0

def nilpotentOrbitMatrix (N : Mat n) (r : ℝ) : Mat n := NormedSpace.exp ((Complex.I * r) • N)

/-- Pure degeneration LMHS-like data for a PuncturedLineVariation, effective along its line. -/
structure PolarizedNilpotentLift (W : PuncturedLineVariation B n) where
  /-- Pure weight with sign reversed. -/
  d : ℕ
  pos : 0 < d
  N : Mat n
  Q : Pairing n
  iso (y p) : B.Valid y p → Q.Isom ((W.mon y p).val.map (Int.castRingHom ℂ))
  comm (y p) : B.Valid y p → Commute N ((W.mon y p).val.map (Int.castRingHom ℂ))
  nil : IsNilpotent N
  skew : Q.Skew N
  lowers (y p) : B.IsBasedPath y p → Lowers N (W.hodgeFiltration y p)
  mw (j : ℤ) (v : n → ℂ) : v ∈ mw N j ↔ ∀ i, j < d - (W.wt i : ℤ) → v i = 0
  horiz (y t) (p : Path (0 : ℂ) t) : B.Valid y p →
    VHS.Horizontal (fun z : (ι → ℂ) × ℂ =>
      W.hodgeFiltration z.1 (p.trans (.segment t z.2)).toContinuousMap) (y, t)
  polarized : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ p, B.IsBasedPath y p → ∀ r, 0 ≤ r →
    B.shallow y r (p 1) → ∀ Y, c * (r + 1) ≤ Y →
      Antipodal Q (- (d : ℤ)) (push (nilpotentOrbitMatrix N Y) (W.hodgeFiltration y p))

def PuncturedLineVariation.Map {m : Type} [Fintype m] [DecidableEq m] (W : PuncturedLineVariation B n) (V : PuncturedLineVariation B m)
    (A : Matrix m n ℚ) : Prop :=
  let A' := A.map (Rat.castHom ℂ)
  (∀ y p, B.Valid y p →
    A' * (W.mon y p).val.map (Int.castRingHom ℂ) =
    (V.mon y p).val.map (Int.castRingHom ℂ) * A') ∧
  ∀ y p, B.IsBasedPath y p → ∀ z, A' * (W.hod y p z).val = (V.hod y p z).val * A'

/-- Presentation as subquotient such that vertical log acts by zero on our PuncturedLineVariation. -/
structure PolarizedLift (W : PuncturedLineVariation B n) where
  m : Type
  l : Type
  [fm : Fintype m]
  [dm : DecidableEq m]
  [fl : Fintype l]
  [dl : DecidableEq l]
  P : PuncturedLineVariation B m
  polarization : PolarizedNilpotentLift P
  L : PuncturedLineVariation B l
  inject : Matrix m l ℚ
  project : Matrix n l ℚ
  into : L.Map P inject
  onto : L.Map W project
  inj : Function.Injective inject.mulVec
  surj : Function.Surjective project.mulVec
  N : Mat l
  lift : polarization.N * inject.map (Rat.castHom ℂ) = inject.map (Rat.castHom ℂ) * N
  zero : project.map (Rat.castHom ℂ) * N = 0

attribute [instance] PolarizedLift.fm PolarizedLift.dm PolarizedLift.fl PolarizedLift.dl

def PuncturedLineVariation.HasPolarizedLift (W : PuncturedLineVariation B n) : Prop := Nonempty (PolarizedLift W)

end OAI.NumberTheory.Transcendence.IteratedPeriods
