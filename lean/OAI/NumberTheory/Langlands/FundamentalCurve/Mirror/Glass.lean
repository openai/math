module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glide
public import OAI.NumberTheory.Langlands.GradeBasic
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-! Graded cameras. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Filter Topology
open Matrix
open scoped Ac Space
set_option autoImplicit false

variable {n Λ : Type}
variable {C : Ac.{0}} [Abel C]

/-- Camera on one stage. -/
structure Glass (n Λ : Type) (X : C) where
  R : (n → ℤ) → Ribbon X
  wind : Slider n X
  slide : Λ → Slider n X

variable [Space C] [Measured C] [LengthComplete C]
variable [Fintype n] [DecidableEq n] [Phases] [Division] [TorsionData]

/-- Camera properties. -/
structure Glass.Valid (T : Λ → Matrix n n ℤ) {X : C} (c : Glass n Λ X) : Prop where
  aerial : Aerial c.R
  wind : Glide c.R 1 c.wind
  slide (l) : Glide c.R (T l) (c.slide l)

section
variable {κ : Type} [Fintype κ] [LinearOrder κ] {X Y : C} (g : Grading X Y κ)

/-- Local call bound and lower regularity. -/
def Premium (D : Sb X → EReal) (k) (w r : ℝ) :=
  D (g.cut k).ker ≠ ⊥ ∧
  ∀ Z, (g.cut k).ker ≤ Z → Z ≤ (g.cut k).dom →
    D Z ≤ D (g.cut k).ker + ↑(r+w*(rk Z-rk (g.cut k).ker) : ℝ)
end


variable {I : Type} {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
variable {X Y : I → C}

/-- Dynamics of graded cameras.

The unit wind (for nonzero probes) and all label slides preserve
each stage filtration exactly. In the limit, separately for
each probe p, we approach the slope prediction deg(T key, p):
each grading step pays a premium to ensure the upper degree bound
on that step with this slope; sum premiums tends to zero.
-/
structure Focus (U : UFrame I) (T : Λ → Matrix n n ℤ)
    (g : ∀ i, Grading (X i) (Y i) (κ i)) (r : ∀ i, κ i → Λ)
    (c : ∀ i, Glass n Λ (X i)) : Prop where
  valid (i) : (c i).Valid T
  wind (i a b) : (g i).Filtered (g i) ((c i).wind a b)
  slide (i l a b) : (g i).Filtered (g i) ((c i).slide l a b)
  sharp {p} (hp : p ≠ 0) : ∃ f : ∀ i, κ i → ℝ,
    Tendsto (fun i => ∑ k, f i k) U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, ∀ k,
      Premium (g i) ((c i).R p).deg k (deg (T (r i k)) p) (f i k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
