module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Leaves
public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Field recovery for the span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Sites Shape GalCompact

variable {k : Type} [Field k]

/-- Arithmetic unramifiedness over S. -/
def OnStage (F : Type) [Field F] [NumberField F] (S : Cof) : Prop :=
  ∀ p ∈ S.val, (FinPlace.ratEquiv.symm p).Unram F

variable (C : Canvas k) [GalCompact C.K]
section
variable {S : Cof} {X : Type}

/-- Compatibility of the stage sheeting σ with the absolute Galois set τ. -/
def Services (σ : Sheeting (C.Band (right S)) X) (τ : Sheeting (AbsGal ℚ) X) : Prop :=
  ∀ x, σ (C.pi (right S) x) = τ (gal C.K x)

/-- The pointed connected Galois set of F: transitive with the
specified open stabilizer (i.e. the coset set for that stabilizer). -/
def RepresentsField (τ : Sheeting (AbsGal ℚ) X) (x : X)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : Prop :=
  SheetTransitive τ ∧ ∀ g, τ g x = x ↔ g ∈ Set.range ι.galMap

end

/-- Recovery of the category of finite Galois sets through deletion,
and exact occurrence of fields at each stage. In associated-frame coordinates
for finite étale covers, transition across deletion (including time) is
restriction along `send` by the span label. Maps are just maps of finite sets
satisfying the indicated equivariance condition; these statements hence
give full faithfulness + compatibility, and exhaustiveness in the union.
`Has` detects occurrence as the coset-field on `Leaves`, see `has_iff`. -/
structure Census : Prop where
  read {S X} [Finite X] (σ : Sheeting (C.Band (right S)) X) :
    ∃! τ, C.Services σ τ
  complete {X} [Finite X] (τ : Sheeting (AbsGal ℚ) X) :
    ∃ S, ∃ σ : Sheeting (C.Band (right S)) X, C.Services σ τ
  arrows {S X Y} [Finite X] [Finite Y] (f : X → Y)
      {σ : Sheeting (C.Band (right S)) X} {τ}
      {σ' : Sheeting (C.Band (right S)) Y} {τ'}
      (r : C.Services σ τ) (r' : C.Services σ' τ') :
    SheetEquivariance τ τ' f ↔ SheetEquivariance σ σ' f
  change {S T X} [Finite X] (d : ok (right S) (right T))
      {σ : Sheeting (C.Band (right T)) X} {τ} (r : C.Services σ τ) :
    C.Services (σ.comp (C.send d)) τ
  occurs {F} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (S) :
    C.Has (KF C.K ι) (right S) ↔ OnStage F S
  model {F} [Field F] [NumberField F] (ι : ClosureHom ℚ F) {S}
      (h : C.Has (KF C.K ι) (right S)) {τ} (r : C.Services h.sheets τ) :
    RepresentsField τ (↑(1 : C.K)) ι
  detects {S X} [Finite X] {σ : Sheeting (C.Band (right S)) X} {τ}
      (r : C.Services σ τ) {x} {F} [Field F] [NumberField F]
      {ι : ClosureHom ℚ F} (rt : RepresentsField τ x ι) :
    C.Has (KF C.K ι) (right S)
  connected {S X} [Finite X] (σ : Sheeting (C.Band (right S)) X) (t : SheetTransitive σ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (ι : ClosureHom ℚ F)
      (p : C.Has (KF C.K ι) (right S)) (e : Leaves (KF C.K ι) ≃ X),
      SheetEquivariance p.sheets σ e

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
