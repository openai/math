module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.Base
public import OAI.NumberTheory.Transcendence.MumfordTate.H.TraceSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Kahler.GaugePolar

/-!
# Package of realization inputs for CI finiteness
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Groups Cell


/-- Weight and Hodge range on a realization system. -/
structure Bounds {n : Type} [DecidableEq n] [Fintype n] {I : Type*}
    {K : IntermediateField ℚ ℂ} (X : RSys K I n) (h : HT → I) (m : ℤ) : Prop where
  weight : X.PureWeight h m
  top : X.F h 0 = ⊤
  bot : X.F h (m+1) = ⊥

/-- Archimedean realization input, together with its variation for smooth
projective objects. -/
structure ArchInput where
  rule : FrameRule ⊤ HT
  natural : rule.Natural
  bounds {Y : SchFT ℂ} [Smooth Y.π] [IsProjective Y.π]
      {m : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : (single Y).Frames (.id ℂ) m n) :
    Bounds (rule.obj r) id m
  polarizes [HBFinite] {k : Type} [Field k] (s : k →+* ℂ) :
    ((rule.slot weilParam).gauge s).Polarizes
  fil : IVHS.SingleFil
  mem {Y : SchFT ℂ} [Smooth Y.π] [IsProjective Y.π]
      {m : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : (single Y).Frames (.id ℂ) m n) (p v) :
    v ∈ (rule.obj r).F id p ↔ r.B v ∈ fil Y m p
  variation : IVHS.LineVariation.{0} fil

/-- Full systems input, over a given number field. -/
structure FullInput (K : IntermediateField ℚ ℂ) [NumberField K] where
  A : ArchInput
  sys : FrameRule K (RI K)
  natural : sys.Natural
  hod (z : HT) : sys.slot (.hod z) = A.rule.slot z
  geometric {X : Cell (SchFT K)} {m : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : X.Frames (algebraMap K ℂ) m n) :
    sys.Geometric (sys.obj r) ∧ (sys.obj r).Etale
  matrices {X : Cell (SchFT K)} {m : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : X.Frames (algebraMap K ℂ) m n) (ℓ : Nat.Primes) :
    ∃ b : Module.Basis n ℚ_[ℓ] ((CellGal.bar X).ET ℓ m), ∀ σ,
      LinearMap.toMatrix b b (CellGal.rho X ℓ m σ) = ((sys.obj r).rhoAdic ℓ σ).val
  integral {X : Cell (SchFT K)} {m : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : X.Frames (algebraMap K ℂ) m n) :
    X.IntegralBasis _ m r.b → (sys.obj r).ZFrame
  finiteness : Finiteness sys.Geometric

/-- Assembly node collecting realization inputs needed for Shafarevich
finiteness of CI. -/
class RealizationInput : Prop where
  input (K : IntermediateField ℚ ℂ) [NumberField K] : Nonempty (FullInput K)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
