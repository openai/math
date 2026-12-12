module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FilteredConnections

/-!
# Strictness over the model

Compatible maps between sound systems are strict for the de Rham
filtrations. This also gives the mono and epi statements. For *Arithmetic estimates*
around L18604–7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Module

/-- de Rham strictness over the base. -/
structure Panel.Map.Crisp {p : ℕ} [Fact p.Prime] {H : Hall}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {X : Panel p H m} {Y : Panel p H n} (f : X.Map Y) : Prop where
  strict {R : Type} [CommRing R] (x : H.A →+* R) (i : ℤ) :
    (X.dFlag x i).map (f.dR.map x).mulVecLin =
      (f.dR.map x).mulVecLin.range ⊓ Y.dFlag x i
  mono {R : Type} [CommRing R] (x : H.A →+* R) :
    f.Mono → X.dFlag x = (Y.dFlag x).comap (f.dR.map x)
  epi {R : Type} [CommRing R] (x : H.A →+* R) :
    f.Epi → Y.dFlag x = (X.dFlag x).map (f.dR.map x)
  rank {k : Type} [Field k] (x : H.A →+* k) (s : H.Mark) (i : ℤ) :
    finrank k ((X.dFlag x i).map (f.dR.map x).mulVecLin) =
      finrank ℂ (((X.fiber s).F i).map (f.β.map (algebraMap ℚ ℂ)).mulVecLin)

class ModelStrictness : Prop where
  crisp {p : ℕ} [Fact p.Prime] {H : Hall}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {X : Panel p H m} {Y : Panel p H n} (f : X.Map Y) :
    X.Sound → Y.Sound → f.Crisp

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
