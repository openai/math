module

public import OAI.NumberTheory.Vojta.Statements

/-!
# Canonical bundles and section values for effective bounded-degree inequalities

The exterior rank here equals the Krull dimension. The fibre of a module at
a point over a ring is the space of global sections of its pullback.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical

namespace OAI.NumberTheory.Vojta.FixedRank

variable {X Y : Scheme.{0}} {k : Type} [Field k]

/-- Canonical bundle with exterior rank fixed by the Krull dimension. -/
def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

/-- For smooth proper integral varieties (in char zero). -/
structure LogFacts (π : X ⟶ sp k) : Prop where
  snc (D : X.IdealSheafData) : HasSimpleNormalCrossings D → HasNormalCrossings D
  empty : HasSimpleNormalCrossings (vanishing (X := X) ∅)
  empty_log (L : X.Modules) (h : Canonical π L) :
    Nonempty (logCanonicalBundle π (vanishing ∅) ≅ L)
  divisor (D : X.IdealSheafData) : HasNormalCrossings D →
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧ D = vanishing (D.support : Set X)
  geometric (D : X.IdealSheafData) : HasNormalCrossings D ↔ HasNormalCrossings (D.comap (proj π))
  canonical (D : X.IdealSheafData) (hD : HasNormalCrossings D) :
    IsLine (logCanonicalBundle π D) ∧
    ∀ L, IsLogCanonicalBundle π D L ↔ Nonempty (logCanonicalBundle π D ≅ L)

/-- For proper integral X in characteristic zero. -/
structure VarietyFacts (π : X ⟶ sp k) : Prop where
  dim : ∃ d : ℕ, topologicalKrullDim X = d
  finite (L : X.Modules) (h : IsLine L) :
    letI := globals π L
    FiniteDimensional k Γ(L, ⊤)
  positivity (L M : X.Modules) (h : IsLine L) (e : L ≅ M) :
    (Big π L ↔ Big π M) ∧ (Ample L ↔ Ample M)
  log : Smooth π → LogFacts π

variable {R : Type} [CommRing R] {L : X.Modules}

/-- Section pullback. -/
def pull {U : X.Opens} (f : Y ⟶ X) (s : Γ(L, U)) : Γ(pb f L, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s

abbrev Fibre (L : X.Modules) (x : sp R ⟶ X) := (Γ(pb x L, ⊤) : Type)

-- Include map by identity for the scalar convention of Mathlib (cf. Modules.Tilde).
scoped instance fibreModule (L : X.Modules) (x : sp R ⟶ X) : Module R (Fibre L x) :=
  Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫
    (sp R).presheaf.map (𝟙 ⊤).op).hom

/-- Section value. -/
def value {U : X.Opens} (s : Γ(L, U)) (x : sp R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) : Fibre L x :=
  (pb x L).presheaf.map (homOfLE h).op (pull x s)

end OAI.NumberTheory.Vojta.FixedRank
