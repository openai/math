module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorPoint
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD

/-!
# Pair space

From any closed global form combine
* its coordinates in de Rham cohomology
* its coefficient sequence read by the box.

Their joint image (complexified) is the space to which the crystalline
detection property `Detects` will apply.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory AlgebraicGeometry LogSch LogFam Opposite Vertex Geo Cell Module

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  space Map.space spaceScalar

section
variable {K : Type} [CommRing K]

/-- Closed global forms. -/
abbrev Sheet (X : SchFT K) (i : ℤ) := (gforms X).cycleSub K i

end

section
variable {K : Type} [Field K]

/-- Cohomology class of form. -/
def sheetClass (X : SchFT K) (i : ℤ) : Sheet X i →ₗ[K] (Cell.single X).HD i :=
  (singleD i X).symm.toLinearMap ∘ₗ
    ((dRforms K).app _).HLinear (dRforms_linear _) i ∘ₗ
      (gforms X).clLinear K i

lemma sheetClass_apply (X : SchFT K) (i : ℤ) (a : Sheet X i) :
    sheetClass X i a =
      (singleD i X).symm (((dRforms K).app _).H i ((gforms X).cl a.val)) := rfl

end

namespace Box

variable {n : ℕ} {I : Type} (B : Box n) (X : SchFT ℚ)
    (x : X.X.pt (B.R (full n))) (d : Basis I ℚ ((Cell.single X).HD ((n:ℤ)+1)))

def pair : Sheet X ((n:ℤ)+1) →ₗ[ℚ] (I → ℂ) × (ℕ → ℂ) where
  toFun a := (fun j => (d.repr (sheetClass X _ a) j : ℂ), fun j => (B.reading X x a.val j : ℂ))
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp [Rat.smul_def]

lemma pair_apply (a : Sheet X ((n:ℤ)+1)) :
    B.pair X x d a =
      (fun j => (d.repr (sheetClass X _ a) j : ℂ), fun j => (B.reading X x a.val j : ℂ)) := rfl

/-- Complex span. -/
def pairs : Submodule ℂ ((I → ℂ) × (ℕ → ℂ)) :=
  Submodule.span ℂ (Set.range (B.pair X x d))

lemma pair_mem (a : Sheet X ((n:ℤ)+1)) : B.pair X x d a ∈ B.pairs X x d :=
  Submodule.subset_span (Set.mem_range_self _)

end Box

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
