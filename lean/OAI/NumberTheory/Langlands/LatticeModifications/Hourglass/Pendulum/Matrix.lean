module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-!
# Active matrix cost by entries

Use `Slots.cost_match`, `Slots.rank_match` to compare costs and ranks
across isomorphic presentations. Inputs: entries. Feed, e.g.,
a whiskered decomposition (`Slots.wl`) on the one side, a
reindexed one on the other; then use `Slots.entry_wl`,
`Slots.entry_reindex`, `entry_matrix` to compute.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

def append {N : Ac.{0}} [Tensor N] (A : N) {X Y D E : N}
    (h : Mor (X ⊗ₒ D) (Y ⊗ₒ E)) : Mor ((A ⊗ₒ X) ⊗ₒ D) ((A ⊗ₒ Y) ⊗ₒ E) :=
  (tAssoc _ _ _).hom ≫ₐ A ◁ₐ h ≫ₐ (tAssoc _ _ _).inv

variable {B : Bench} {ι κ : Type} [Fintype ι] [Fintype κ]
  (A : ι → B.N) (C : κ → B.N)

open Slots (std)

/-- Active matrix. Double sum as in Machine.fire. -/
def matrix (f : ∀ i j, B.Arr (A i) (C j)) : B.Arr (bipro A) (bipro C) :=
  ∑ i, ∑ j, (std A).proj i ≫ₐ f i j ≫ₐ (std C).incl j

theorem entry_matrix (f : ∀ i j, B.Arr (A i) (C j)) (i : ι) (j : κ) :
    (std A).entry (std C) (matrix A C f) i j = f i j := by
  have : matrix A C f = (std A).row (fun i => (std C).col (f i)) := by
    simp only [matrix, Slots.row, Slots.col, Mor.seq_sum]
  rw [this, Slots.entry, ← Mor.seq_assoc, Slots.incl_row, Slots.col_proj]

namespace Slots

variable {A C} {A' : ι → B.N} {C' : κ → B.N} {X Y X' Y' : B.N}

theorem cost_match (x : Slots A X) (y : Slots C Y)
    (x' : Slots A' X') (y' : Slots C' Y') {H : Heart} (e : B.Eye H)
    (f : B.Arr X Y) (g : B.Arr X' Y')
    (u : ∀ i, IsoA (B.F (A i)) (B.F (A' i)))
    (v : ∀ j, IsoA (B.F (C j)) (B.F (C' j)))
    (h : ∀ i j, x.entry y f i j ≫ₐ (v j).hom = (u i).hom ≫ₐ x'.entry y' g i j) :
    e.cost f = e.cost g := by
  rw [← e.cost_seq_iso _ (y.iso y' v).hom_isIso, ← e.cost_iso_seq (x.iso x' u).hom_isIso g]
  exact congrArg e.cost (x.square y x' y' f g _ _ h)

end Slots
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
