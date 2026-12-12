module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.SquareDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.LogDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-!
# Extension in the full category (ex:logs)

We supplement `LogExample` by stating the extension as geometric
systems over ℚ, in the same bases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example
open Cell AlgebraicGeometry Groups Matrix Deep

variable {ι : Type} [DecidableEq ι] [Fintype ι]

variable (ι) in
/-- Copies of ℚ(0). -/
abbrev trivialSystem : Sys ⊥ ι := RSys.trivialSys _ _ ι

/-- Upgrade to full systems, in the explicit bases of `ExtensionShape`. -/
structure FullShape (X : Sys ⊥ (Option ι)) : Prop extends
    ExtensionShape (X.restrict qbar RI.hod) where
  geometric : Geometric comparisonPP ⊥ X
  monoFull : tateSys.IsHom X (inc ι)
  epiFull : X.IsHom (trivialSystem ι) (proj ι)
  charpoly (p σ) :
    (X.rho p σ).val.charpoly =
      ((tateSys.sum (trivialSystem ι)).rho p σ).val.charpoly

def LogFull : Prop :=
  ∀ r : (cell marks23).Frames (algebraMap ℚ ℂ) 1 (Option (Fin 2)),
    r.hsys.dual = system logs23 →
    FullShape (r.sys comparisonPP ⊥).dual

/-- Explicit bridge to the common rational group of G for the example √2. -/
def Square.GroupIdentification : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] [DecidableEq (k →+* ℂ)]
    (r : Square.PointFrame (k := k)) d u G,
    Square.Picture r d u G → G = (r.sys comparisonPP ⊥).group

end OAI.NumberTheory.Transcendence.MumfordTate.Example
