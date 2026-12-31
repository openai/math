module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.FieldClaims
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Two trace readings at a negative-degree spot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup LocalWeil WeilDegree
open scoped ComplexConjugate

/-- A spot for comparison of traces. -/
structure Spot (F : Type) [Field F] [NumberField F] where
  v : FinPlace F
  w : LocalWeil v.Comp
  neg : deg w < 0

variable {F : Type} [Field F] [NumberField F]
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  (e : ClosureHom ℚ F)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)
  (X : FRep (QpBar ℓ) (AbsGal F))


def placeGal (v : FinPlace F) (w : LocalWeil v.Comp) : AbsGal F :=
  v.loc.galMap (toGalois _ w)

def gRead (v : FinPlace F) (w : LocalWeil v.Comp) : ℂ :=
  ι (X.char (placeGal v w)) / X.dim

def aRead (v : FinPlace F) (w : LocalWeil v.Comp) : ℂ :=
  ((aut K e ι X).locFin v).weilPart.char w / X.dim

namespace Spot
variable (z : Spot F)

def prime := z.v.p
def n := (-deg z.w).toNat
def gal := placeGal z.v z.w
def geo := gRead ι X z.v z.w
def spectral := aRead K e ι X z.v z.w

end Spot

/-- Needed consequences of purity away from the coefficient prime. -/
structure Glassy (v : FinPlace F) : Prop where
  lc : IsLocallyConstant (gRead ι X v)
  cm w : gRead ι X v w ∈ maximalCM ℂ
  inv w : gRead ι X v w⁻¹ = conj (gRead ι X v w)

class Glass [PeriodRings] : Prop where
  glass {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {X : FRep (QpBar ℓ) (AbsGal F)} :
    Cool ι X → ∀ {v : FinPlace F}, v.p.val ≠ ℓ → Glassy ι X v

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
