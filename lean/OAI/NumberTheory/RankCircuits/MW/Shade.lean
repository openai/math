module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Trop

/-!
# Reading in a lower resolution
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth
set_option autoImplicit false

variable {G g : Scale}

/-- Correspondence, with the scale comparison included for arithmetic closure. -/
@[trop_unfold] def Shade (x : G.R) (a : g.R) : Prop :=
  g ≤ G ∧ x.val =ₐ[g.v] a.val

namespace Shade
variable {x y : G.R} {a b : g.R}

theorem read (le : g ≤ G) (m : g.Mod x.val) : Shade x (g.res x.val) := by rtrop
theorem res (le : g ≤ G) {v : ℝˢ} (m : g.Mod v) : Shade (G.res v) (g.res v) := by rtrop
theorem zero (le : g ≤ G) : Shade (0:G.R) (0:g.R) := by rtrop
theorem one (le : g ≤ G) : Shade (1:G.R) (1:g.R) := by rtrop
theorem two (le : g ≤ G) : Shade (2:G.R) (2:g.R) := by rtrop

theorem le (p : Shade x a) (q : Shade y b) :
    a ≤ b ↔ x ≤ₐ[G.res g.v] y := by rtrop

theorem add (p : Shade x a) (q : Shade y b) : Shade (x+y) (a+b) := by rtrop
theorem sub (p : Shade x a) (q : Shade y b) : Shade (x-y) (a-b) := by rtrop
theorem half (p : Shade x a) : Shade (x/2) (a/2) := by rtrop
theorem max (p : Shade x a) (q : Shade y b) :
    Shade (max x y) (max a b) := by rtrop
theorem mul (p : Shade x a) (q : Shade y b) : Shade (x*y) (a*b) := by
  have := p.2.mul q.2 (by rtrop) (by rtrop)
  rtrop
theorem square (p : Shade x a) : Shade (x^2) (a^2) := by rw [sq,sq]; exact p.mul p
