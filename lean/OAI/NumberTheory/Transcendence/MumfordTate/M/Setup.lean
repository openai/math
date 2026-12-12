module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageCell
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Probe
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

/-!
# Betti coordinates on a stage

Raw premeasurement setup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open AlgebraicGeometry Module

namespace Stage

abbrev B (S : Stage) {k : Type} [CommRing k] [Algebra ℚ k]
    (s : k →+* ℂ) (x : k) (R : Type) [AddCommGroup R] :=
  (S.atPt x).HB (Sp.pt s) R S.r

abbrev hereB (S : Stage) (R : Type) [AddCommGroup R] :=
  S.B (algebraMap ℚ ℂ) S.a R

end Stage

/-- Raw setup: stage + probe + rational basis. -/
structure Setup extends Stage where
  u : ℕ
  f : ℕ
  t : ℕ
  P : Probe toStage.base (Fin u) (Fin f) (Fin t)
  b : Basis (Fin u ⊕ Fin f ⊕ Fin t) ℚ (toStage.hereB ℚ)

namespace Setup

abbrev U (S : Setup) := Fin S.u
abbrev F (S : Setup) := Fin S.f
abbrev T (S : Setup) := Fin S.t
abbrev indices (S : Setup) := S.U ⊕ S.F ⊕ S.T

end Setup
end OAI.NumberTheory.Transcendence.MumfordTate.M
