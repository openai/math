module

public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.EN.GoodWorld

/-!
# Entropy geometries for noise

Hypotheses for constructing channels and thermal profiles.
For channels we don't need full grouped split projection if the weaker
`PadComplete` hypothesis holds: any Cauchy sequence of states "as seen on
A with disposable independent auxiliaries" has a limit on A alone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open EN Lab Filter
open scoped Topology

variable {G : Geo finiteKit}

/-- Swap the two pads. -/
def padSwap (A B C : Lab finiteKit) :
    Gate ((A.prod B).prod C) ((A.prod C).prod B) :=
  (Gate.assoc ..).trans (((Gate.refl A).prod (.swap B C)).trans (Gate.assoc ..).symm)

/-- Distance after adding an independent pad on each side. -/
def padDist {A B C : Lab finiteKit}
    (x : State G (A.prod B)) (y : State G (A.prod C)) : ℝ :=
  dist (push (padSwap A B C) (x ⊗ₑ 0)) (y ⊗ₑ 0)

/-- Padded-Cauchy descent. -/
def PadComplete (G : Geo finiteKit) : Prop :=
  ∀ (A : Lab finiteKit) (B : ℕ → Lab finiteKit)
    (x : ∀ n, State G (A.prod (B n))),
    Tendsto (fun p : ℕ × ℕ ↦ padDist (x p.1) (x p.2)) atTop (𝓝 0) →
    ∃ y : State G A, Tendsto (fun n ↦ dist (x n) (y ⊗ₑ 0)) atTop (𝓝 0)

/-- A physical register geometry for noise. Split implies `PadComplete`;
we allow either assumption. -/
structure Physical (G : Geo finiteKit) : Prop where
  cone : IsCone G
  descent : Split G ∨ PadComplete G
  hasRate : ∃ w : ℝ, HasRate G w

theorem physical [IsCone G] [Split G] {w : ℝ} (h : HasRate G w) : Physical G :=
  ⟨inferInstance, Or.inl inferInstance, w, h⟩

/-- A family of sets, such as the zero height loci, closed under all
operations used in the noise construction. -/
structure Stable {G : Geo finiteKit} (Z : ∀ A, Set (State G A)) : Prop where
  closed A : IsClosed (Z A)
  convex A : GeoConvex (Z A)
  anchor A (t : ℝ) : EN.anchor G A t ∈ Z A
  push {A B} (g : Gate A B) {x} : x ∈ Z A → EN.push g x ∈ Z B
  tensor {A B x y} : x ∈ Z A → y ∈ Z B → x ⊗ₑ y ∈ Z (Lab.prod A B)
  dilate {A x} (t : ℝ) : x ∈ Z A → Langlands.dilate t x ∈ Z A
  unpad {A : Lab finiteKit} (B : ℕ → Lab finiteKit) (x : ∀ n, State G (A.prod (B n))) {y : State G A} :
    (∀ n, x n ∈ Z (A.prod (B n))) →
    Tendsto (fun n ↦ dist (x n) (y ⊗ₑ 0)) atTop (𝓝 0) → y ∈ Z A

end OAI.NumberTheory.Langlands.Noise
