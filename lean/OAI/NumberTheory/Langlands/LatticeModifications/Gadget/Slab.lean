module
public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Gadget

/-!
# Slicing thick windows

For the vacuum estimates, we want thin-window arguments in a full window.
Subobjects reduced mod depth h are encoded as cuts **above the floor**.
To apply thin estimates to arbitrary cuts on the full window we slice cuts at
a variable base depth, in slabs of thickness h. For cut obstructions to
multiplication this works with *addition* of the two input depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

/-- Kernel of reduction mod depth h. -/
def floor (h : ℝ) (X : N) : G.c.Cut X := Depths.D h (G.c.ev X)

/-- Above the floor. -/
def Slim (h : ℝ) (A : G.c.Cut X) : Prop :=
  G.floor h X ≤ A

/-- Size of cut, subtracting floor. -/
def thin (h : ℝ) (A : G.c.Cut X) : ℝ :=
  G.c.size A - G.c.size (G.floor h X)

/-- Pullback in the window under scalar shift. -/
def back (s : ℝ) (A : G.c.Cut X) : G.c.Cut X :=
  (tau s (G.c.ev X)).pull A

/-- Slab at offset s with thickness h (when h+s ≤ width). -/
def slab (h s : ℝ) (A : G.c.Cut X) : G.c.Cut X :=
  G.back s A ⊔ G.floor h X

/-- Powered rectangle obstruction with independent battery on each input. -/
def Block {D E : N}
    (U : G.c.Cut (X ⊗ₒ D)) (P : G.c.Cut (Y ⊗ₒ E)) (f : Mor (X ⊗ₒ Y) Z)
    (V : G.c.Cut (Z ⊗ₒ (D ⊗ₒ E))) : Prop :=
  G.c.Leads (G.rect U P) (Palet.swim f D E) V

/-- Hall estimate in a slab. All lengths unnormalized. Error per unit
slab thickness. -/
def SlimHall (h : ℝ) (f : Mor (X ⊗ₒ Y) Z)
    {E : N} (P : G.c.Cut (Y ⊗ₒ E)) (e : ℝ) : Prop :=
  ∀ (D : N), G.rank D = 1 →
  ∀ U : G.c.Cut (X ⊗ₒ D), G.Slim h U →
    ∀ V : G.c.Cut (Z ⊗ₒ (D ⊗ₒ E)), G.Slim h V →
      G.Block U P f V → G.thin h U ≤ G.thin h V + h * e

/-- Hall estimate with several inputs and weights. -/
def SlimRow (h : ℝ) {ι : Type*} [Fintype ι] {A B : ι → N}
    (f : ∀ i, Mor (A i ⊗ₒ B i) Z) (w : ι → ℝ)
    {E : N} (P : ∀ i, G.c.Cut (B i ⊗ₒ E)) (e : ℝ) : Prop :=
  ∀ (D : N), G.rank D = 1 →
  ∀ U : ∀ i, G.c.Cut (A i ⊗ₒ D), (∀ i, G.Slim h (U i)) →
    ∀ V : G.c.Cut (Z ⊗ₒ (D ⊗ₒ E)), G.Slim h V →
      (∀ i, G.Block (U i) (P i) (f i) V) →
      ∑ i, w i * G.thin h (U i) ≤ G.thin h V + h * e

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
