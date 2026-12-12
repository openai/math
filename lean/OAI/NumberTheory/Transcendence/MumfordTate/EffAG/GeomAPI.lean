module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Specifications: geometric tests

For schemes and morphisms over any effective noetherian ring, semidecide
properties including smoothness, étaleness, projectivity, relative strict
normal crossings.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

section
variable {X Y : Scheme.{0}} {ι : Type}

/-- Smoothness and the specified relative dimension. -/
def SmoothDim (f : X ⟶ Y) (n : ℕ) : Prop :=
  Smooth f ∧ ∀ x, f.rdim x = n

/-- Sections on U give smooth coordinates. -/
def CoordOn (f : X ⟶ Y) (U : X.Opens) (z : ι → Γ(X, U)) : Prop :=
  ∀ x (hx : x ∈ U), f.Coord x (fun i => X.germOs U x hx (z i))

/-- Sections on U give étale coordinates. -/
def ChartOn (f : X ⟶ Y) (U : X.Opens) (z : ι → Γ(X, U)) : Prop :=
  ∀ x (hx : x ∈ U), f.Chart x (fun i => X.germOs U x hx (z i))

end

/-- Collection of semidecision procedures. -/
def geomTests {R : Type} [CommRing R] [ERep R] (X : SchFT R) [AGFrame X]
    {Y : Scheme.{0}} (f : X.X ⟶ Y) : ETask :=
  semi (IsProjective f) ∧ₑ
  semi (IsQuasiProjective f) ∧ₑ
  semi (Smooth f) ∧ₑ
  semi (Etale f) ∧ₑ
  (INPUT n : ℕ, semi (SmoothDim f n)) ∧ₑ
  (EFIN ι, INPUT D : ι → X.X.IdealSheafData, semi (f.SNC D)) ∧ₑ
  (EFIN ι, INPUT (U : X.X.Opens) (z : ι → Γ(X.X, U)),
    semi (CoordOn f U z) ∧ₑ semi (ChartOn f U z))

class GeomAPI : Prop where
  idealOps : Can (ERING R, ESCH R X,
    mulOps X.X.IdealSheafData ∧ₑ addOps X.X.IdealSheafData)

  tests : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y, geomTests X f.hom)

  -- Ring version: need a presentation as input (manual)
  formal : Can (ERING R S, INPUT (φ : R →+* S) (_v : RingView φ),
    semi φ.FormallySmooth ∧ₑ semi φ.FormallyEtale ∧ₑ
      (EFIN ι, INPUT z : ι → S, semi (φ.FormalCoord z) ∧ₑ semi (φ.FormalChart z)))

attribute [effect] GeomAPI.tests GeomAPI.idealOps

@[effect] lemma geomTests_pi [SchAPI] [GeomAPI] :
    Can (ERING R, ESCH R X, geomTests X X.π) := by
  eff_intro _ _ _ _ _ X _ _
  eff_change geomTests X X.toBase.hom
  eff


namespace GeomEff

variable [SchAPI] [SubAPI] [GeomAPI]

@[effect] lemma tests_open :
    Can (ERING R, ESCH R X Y, INPUT (f : X ⟶ Y) (U : X.X.Opens),
      geomTests (X.openSub U) (U.ι ≫ f.hom)) := by
  eff_intro _ _ _ _ _ X _ _ _ _ _ f U
  eff_change geomTests (X.openSub U) (X.openImm U ≫ f).hom
  eff

@[effect] lemma tests_open_pi :
    Can (ERING R, ESCH R X, INPUT U : X.X.Opens,
      geomTests (X.openSub U) (U.ι ≫ X.π)) := by
  eff_intro _ _ _ _ _ X _ _ U
  eff_change geomTests (X.openSub U) (X.openSub U).π
  eff

@[effect] lemma tests_closed :
    Can (ERING R, ESCH R X Y, INPUT (f : X ⟶ Y) (I : X.X.IdealSheafData),
      geomTests (X.closedSub I) (I.subschemeι ≫ f.hom)) := by
  eff_intro _ _ _ _ _ X _ _ _ _ _ f I
  eff_change geomTests (X.closedSub I) (X.closedImm I ≫ f).hom
  eff

@[effect] lemma tests_closed_pi :
    Can (ERING R, ESCH R X, INPUT I : X.X.IdealSheafData,
      geomTests (X.closedSub I) (I.subschemeι ≫ X.π)) := by
  eff_intro _ _ _ _ _ X _ _ I
  eff_change geomTests (X.closedSub I) (X.closedSub I).π
  eff

end GeomEff

end OAI.NumberTheory.Transcendence.Effective
