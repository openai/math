module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Mill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Bound

/-!
# Normal form of an axle on the disc
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open  OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Tube Pricing
open Costume Matrix Play Index ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt
open scoped Matrix.Norms.Elementwise
open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime] [Theory]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

variable (p) in
def bead (a : ℕ) := arrive p a (bar p)

variable (p) in
lemma bead_regular [Theta][Divisors] (a : ℕ) : IsRegular (bead p a) := by
  obtain ⟨u, e⟩ := (assoc_pin p a).symm
  rw [bead, ← e]
  exact (pin_reg p a).mul u.isUnit.isRegular

namespace Mill

variable (M : Mill p I k)

structure Split (a : ℕ) (sharp : Bool) (c : I → Shade) where
  weight : I → ℕ
  palette : I → ℝ
  small : ∀ i, weight i ≤ k
  phase : ∀ i, Phase sharp (c i) (palette i)
  ref : Change I (Pad p a)
  fixed : ∀ᶠ j in germ p, cross (stir a j) ref = ref
  basis : Change I (Pad p a)
  split : M.blade.map (view p a) * ref.val = basis.val * diagonal (fun i => bead p a ^ weight i)
  U : Change I (Pad p a)
  V : Change I (Pad p a)
  Z : Change I (Pad p a)
  factor : basis = U * V * Z
  upper : ∀ i j, ¬ c i ≤ c j → U.val i j = 0
  lower : ∀ i j, ¬ c i ≤ c j → U⁻¹.val i j = 0
  safe : Safe V
  block : Block palette V
  grade : Block weight Z

end Mill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
