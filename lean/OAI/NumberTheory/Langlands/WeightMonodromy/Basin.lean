module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Scale
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Rays
public import OAI.NumberTheory.Langlands.Layout.Supported
public import OAI.NumberTheory.Langlands.Defect

/-!
# Basin sides, low vertices and low layouts

By convention, take the slab on the **base window** at a place v:
[-1 / n_v, 0], upper endpoint written as base + height.

Read from it to a degree-one box. Low vertices (labels in K₁ lifting one K₀
label) are tapped readings in that box, transferred back here.
A low layout need only represent them at low defect.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Restr Incidence

variable {K F : GField} (r : Request K F) {C : Ac}

namespace Restr.Request

def height (v : r.V) : ℝ := (r.world.n v)⁻¹
def base (v : r.V) : ℝ := -r.height v
def top (v : r.V) : ℝ := r.base v + r.height v

open Classical in
/-- Floor raised from the base to zero when reading into a zero-degree box. -/
def baseFloor (v : r.V) (w : r.V) : ℝ := if w = v then r.base v else 0

/-- Slab on base window. -/
abbrev board (D : Diagram C r.V r.A K.G) (v : r.V) (x : r.A → ℝ) : C :=
  (D.loc v).slab x (r.base v) (r.top v)

def baseRead (D : Diagram C r.V r.A K.G) (v : r.V) (x : r.A → ℝ) :
    Mor (r.board D v x) (D.box x (r.baseFloor v)) :=
  D.read v x (r.baseFloor v) (r.base v) (r.top v)

end Restr.Request

namespace Sparse

variable {K₀ K₁ : GField}

/-- Low label type. -/
abbrev Label (h₀ : K₀ ≤ K₁) (g : K₀.G) :=
  {a : K₁.G // GField.res h₀ a = g}

variable [Abel C]

/-- One low vertex on the base window. -/
def pool (D : Diagram C r.V r.A K.G) (v : r.V) (x : r.A → ℝ)
    (M : ℝ) (K₀ : GField) (h : K₁ ≤ K) (a : K₁.G) : Sb (r.board D v x) :=
  (r.baseRead D v x).pull (row D r.world x (r.baseFloor v) (lowOrder K₀)
    ((Band.one a 0 (1 / 16)).comap (GField.res h)) (fun w => tap M w.val.p))

variable [Measured C]

/-- A low layout of this scale, acceptable across all high partners. -/
structure Basin (D : Diagram C r.V r.A K.G) (v : r.V) (x : r.A → ℝ)
    (T M : ℝ) (h₀ : K₀ ≤ K₁) (h : K₁ ≤ K) (g : K₀.G)
    (L : Layout (r.board D v x) (Label h₀ g)) : Prop where
  represents : L.Represents (fun a => pool r D v x M K₀ h a)
  defect : L.defect (len C) ≤ width x / T^2

end Sparse

end OAI.NumberTheory.Langlands.WeightMonodromy
