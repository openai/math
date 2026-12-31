module

public import OAI.NumberTheory.Langlands.FBLMS
public import OAI.NumberTheory.Langlands.BLWindow
public import OAI.NumberTheory.Langlands.Jensen.MarkOn

/-!
# Marked window families

At any width, we can consider subobjects in that window as lattice points.
This gives predicates for families based in a scalar local geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen

open CategoryTheory.Langlands

open Rack FB BLine

universe u
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  (U : Set (BLine K)) (g : Gens (system C) K)
  {X : FB C}

/-- Admissible width on the region. -/
structure Height (d : K → ℝ) : Prop where
  harm : HarmOn U d
  nonneg (z) : pt z ∈ U → 0 ≤ d z

def MarkBL (x : K → BL X) : Prop :=
  ∀ h : Active X, MarkOn (system C) U g (fun z => h.row.point (x z))

def SignedBL (s : Side) (x : K → BL X) : Prop :=
  ∀ h : Active X, SignedOn (system C) U g s (fun z => h.row.point (x z))

variable {d : K → ℝ}

def MarkW (x : ∀ z, Sb (win (d z) X)) : Prop :=
  MarkBL U g (fun z => BL.ofSb (x z))

def SignedW (s : Side) (x : ∀ z, Sb (win (d z) X)) : Prop :=
  SignedBL U g s (fun z => BL.ofSb (x z))

end OAI.NumberTheory.Langlands.Jensen
