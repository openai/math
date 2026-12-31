module

public import OAI.NumberTheory.Langlands.EN.Solar.SolarDefs
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.Physical

/-!
# Geometric hypotheses for compression
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

/-- Properties for a local or generic physical state geometry. -/
structure Basic (H : Geo finiteKit) (w : ℝ) : Prop where
  pos : 0 < w
  rate : HasRate H w
  split : Split H
  control : Control H

/-- Closed dilation-invariant clear subsystem. Intended: height-zero cone in
the generic world. -/
structure Clear (H : Geo finiteKit) where
  set : (A : Lab finiteKit) → Set (State H A)
  closed (A) : IsClosed (set A)
  convex (A) : GeoConvex (set A)
  scale {A} (r : ℝ) (hr : 0 ≤ r) (x : State H A) : x ∈ set A → dilate r x ∈ set A
  gate {A B} (e : A.Gate B) (x) : x ∈ set A → push e x ∈ set B
  prod {A B} (x y) : x ∈ set A → y ∈ set B → x ⊗ₑ y ∈ set (A.prod B)
  line (A) (t : ℝ) : anchor H A t ∈ set A
  proj {A B} (x : State H (A.prod B)) :
    x ∈ set (A.prod B) → (split x).1 ∈ set A ∧ (split x).2 ∈ set B

def Clear.Preserved {H H' : Geo finiteKit} (C : Clear H) (f : Solar H H') : Prop :=
  ∀ A, ∀ x ∈ C.set A, ∀ y ∈ C.set A, dist (f x) (f y) = dist x y

/-- The common geometric hypothesis. -/
structure Good (H : Geo finiteKit) (w : ℝ) : Prop extends Basic H w where
  source : ∃ H₀, Basic H₀ w ∧ IsCone H₀ ∧
    ∃ (C : Clear H₀) (f : Solar H₀ H), C.Preserved f

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
