module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Patch.Baseline
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Coinage
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Actual film

To carry direct measurements (P45), we use the following Actual endpoint
setup. The coefficient year depends only on the width W; the arithmetic
request depends only on the placed Terrain. We pick a fixed frame for
the measurements, above each choice of parameters. Can arrange a
pawn tending to infinity before the final tempo, e.g. for wages.

`Film` is the syntax; eligibility and laws separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush

open Supply Travel Emission
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes}

structure Film (l : g.Scope p) (K : Ac.{0}) [Tensor K] (S : Script) where
  year : ℝ → Year K S
  ask {y} : Terrain l y → S.Request

namespace Film

variable {l : g.Scope p} {y : ℕ → g.QuakeShape} {I : Type}
  {K : Ac.{0}} [Tensor K] {S : Script} (x : Film l K S)

abbrev patch (T : I → Terrain l y) : (S.theme I).Patch := fun i => x.ask (T i)

abbrev years (W : I → ℝ) : Years K (S.theme I) := fun i => x.year (W i)

/-- The Actual endpoint. Independent of wage width. -/
def canon (F : Face) (t : Terrain l y) : Plot.Point frame (S.theme Index).Records :=
  (x.patch fun _ => t).landing F tempo 0

end Film

/-- Extend years with the final measuring frame. -/
abbrev StageIdx (I : Type) := Σ _ : I, Index

variable {I : Type}

abbrev stage (U : UFrame I) : UFrame (StageIdx I) := U.bindConst frame

abbrev finalTempo (U : UFrame I) : Tempo (stage U) := tempo.right U

namespace Film

variable {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {K : Ac.{0}} [Tensor K] {S : Script} (x : Film l K S)

/-- The assembled endpoint. -/
def finalPoint (U : UFrame I) (F : Face) (T : I → Terrain l y) :
    Plot.Point (stage U) (S.theme (StageIdx I)).Records :=
  (x.patch (T ∘ Sigma.fst)).landing F (finalTempo U) 0

theorem finalPoint_apply (U : UFrame I) (F : Face) (T : I → Terrain l y)
    (i : I) (s : Index) :
    (x.finalPoint U F T).data ⟨i,s⟩ = (x.canon F (T i)).data s :=
  rfl

end Film
end OAI.NumberTheory.Langlands.LatticeModifications.Rush
