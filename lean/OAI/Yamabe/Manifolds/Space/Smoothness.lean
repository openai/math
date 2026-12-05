module

public import OAI.Yamabe.Manifolds.Parametric.SpatialDerivatives
public import OAI.Yamabe.Manifolds.Jet.Attributes

namespace OAI

/-!
# Smoothness with parameters

`Space` supplies local ambient coordinates and a continuous parameter. At each
point a smooth function admits a local extension in those coordinates. Its
spatial derivatives vary continuously with the parameter. The order is
measured by `SmoothWithin`, `SmoothAt`, `SmoothOn` or `Smooth`.

Compatibility and local invertibility of the charts are imposed separately
in `RegularModel`.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Yamabe.Manifolds

universe u v

/-- Local ambient coordinates `embedding x` near each `x`, plus a parameter
function `parameter` (constant on ordinary spaces; for parametrized families
the variable of `parameter` is topological, not differentiated). -/
class Space (X : Type u) [outParam (TopologicalSpace X)] where
  ambient : Type u
  [ambientGroup : NormedAddCommGroup ambient]
  [ambientNormedSpace : NormedSpace ℝ ambient]
  embedding : X → X → ambient
  continuousAt_embedding : ∀ x, ContinuousAt (embedding x) x
  parameters : Type u
  [parameterTopology : TopologicalSpace parameters]
  parameter : X → parameters
  continuous_parameter : Continuous parameter

attribute [implicit_reducible, instance] Space.ambientGroup Space.ambientNormedSpace Space.parameterTopology
attribute [implicit_reducible] Space.ambient Space.parameters Space.embedding Space.parameter

open Space

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Same parameter value. -/
def SameLeaf [Space X] (x y : X) : Prop := parameter x = parameter y

/-- No parameters. -/
class Unparameterized (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)] : Prop where
  leaf (x y : X) : SameLeaf x y

section
variable [Space X] [Space Y]

/-- One-point test at `x ∈ s`. Besides continuity, the target parameter comes
locally from a continuous function on the parameter space, and the target
coordinates from a parametric smooth function on the ambient. -/
structure Space.Fits (n : ℕ∞) (f : X → Y) (s : Set X) (x : X) : Prop where
  continuous : ContinuousWithinAt f s x
  parameter_map : ∃ p : Space.parameters X → Space.parameters Y, (∀ᶠ i in 𝓝 (parameter x), ContinuousAt p i) ∧
    ∀ᶠ y in 𝓝[s] x, p (parameter y) = parameter (f y)
  chart : ∀ k : ℕ, (k : ℕ∞) ≤ n →
    ∃ g : Space.parameters X → ambient X → ambient Y, Parametric k g (parameter x) (embedding x x) ∧
      ∀ᶠ y in 𝓝[s] x, g (parameter y) (embedding x y) = embedding (f x) (f y)

/-- C^n (extendible through every finite order ≤ n) within `s` at `x`.
Always includes `x` in the test. Local even for `n = ⊤`. -/
structure SmoothWithin (n : ℕ∞) (f : X → Y) (s : Set X) (x : X) : Prop where
  test : ∀ᶠ y in 𝓝[insert x s] x, Fits n f (insert x s) y

/-- C^n at a point (local even for `n = ⊤`). -/
def SmoothAt (n : ℕ∞) (f : X → Y) (x : X) : Prop := SmoothWithin n f univ x

/-- C^n within the set at every point of it. -/
def SmoothOn (n : ℕ∞) (f : X → Y) (s : Set X) : Prop := ∀ x ∈ s, SmoothWithin n f s x

/-- C^n everywhere. -/
def Smooth (n : ℕ∞) (f : X → Y) : Prop := ∀ x, SmoothAt n f x

end

/-! ### Instances -/

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The choice of band here lets products preserve definitional equality.
instance (priority := 100) Space.normed : Space E where
  ambient := E
  embedding _ x := x
  continuousAt_embedding _ := continuousAt_id
  parameters := E
  parameter _ := 0
  continuous_parameter := continuous_const

instance (priority := 100) : Unparameterized E := ⟨fun _ _ ↦ rfl⟩

end

instance [Space X] [Space Y] : Space (X × Y) where
  ambient := ambient X × ambient Y
  embedding z w := (embedding z.1 w.1, embedding z.2 w.2)
  continuousAt_embedding z :=
    ((continuousAt_embedding z.1).comp continuousAt_fst).prodMk
      ((continuousAt_embedding z.2).comp continuousAt_snd)
  parameters := parameters X × parameters Y
  parameter z := (parameter z.1, parameter z.2)
  continuous_parameter := (continuous_parameter.comp continuous_fst).prodMk (continuous_parameter.comp continuous_snd)

instance [Space X] [Space Y] [Unparameterized X] [Unparameterized Y] : Unparameterized (X × Y) :=
  ⟨fun _ _ ↦ Prod.ext (Unparameterized.leaf _ _) (Unparameterized.leaf _ _)⟩

section
variable {ι : Type*} [Fintype ι] {Z : ι → Type*}
  [∀ i, TopologicalSpace (Z i)] [∀ i, Space (Z i)]

instance : Space (∀ i, Z i) where
  ambient := ∀ i, ambient (Z i)
  embedding z w i := embedding (z i) (w i)
  continuousAt_embedding z := continuousAt_pi.mpr fun i ↦
    (continuousAt_embedding (z i)).comp (continuous_apply i).continuousAt
  parameters := ∀ i, parameters (Z i)
  parameter z i := parameter (z i)
  continuous_parameter := continuous_pi (fun i ↦ continuous_parameter.comp (continuous_apply i))

instance [∀ i, Unparameterized (Z i)] : Unparameterized (∀ i, Z i) :=
  ⟨fun _ _ ↦ funext fun _ ↦ Unparameterized.leaf _ _⟩
end

/-- Induced space, e.g. via a topological embedding. -/
@[implicit_reducible]
def Space.induced {Z : Type u} [TopologicalSpace Z] [Space Z] (f : X → Z)
    (hf : Continuous f) : Space X where
  ambient := ambient Z
  embedding x y := embedding (f x) (f y)
  continuousAt_embedding x := (continuousAt_embedding (f x)).comp hf.continuousAt
  parameters := parameters Z
  parameter x := parameter (f x)
  continuous_parameter := continuous_parameter.comp hf

instance (priority := 10) [Space X] {p : X → Prop} : Space (Subtype p) :=
  Space.induced _ continuous_subtype_val

instance (priority := 10) [Space X] [Unparameterized X] {p : X → Prop} : Unparameterized
    (Subtype p) :=
  ⟨fun x y ↦ Unparameterized.leaf x.val y.val⟩

/-- Use a topological space as a parameter (only continuity required). -/
def Param (X : Type*) := X

instance : TopologicalSpace (Param X) := inferInstanceAs (TopologicalSpace X)

instance : Space (Param X) where
  ambient := PUnit
  embedding _ _ := .unit
  continuousAt_embedding _ := continuousAt_const
  parameters := X
  parameter x := x
  continuous_parameter := continuous_id

attribute [jet_goal f] SmoothWithin
attribute [jet_abbrev] SmoothAt SmoothOn Smooth

end Yamabe.Manifolds

end

end

end OAI
