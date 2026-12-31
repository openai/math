module

public import OAI.NumberTheory.Langlands.SemiRotor

/-!
# Fresh multipliers

For the `def:separated` supply recipe in Paper 5, the 'fresh'
convention of `windows:spin`. We work with **all homogeneous
matrices**, not just the two-grade tests in actual use on dust.

The context is an additive action `C ⟲ N`. The multiplier is in
`N`, using an explicit battery wire of normalized rank one.
Vertices are in `C`, which could be the split rank category or a
whole heart. Each vertex carries a dilation (the `degree`th power
of scalar multiplication in the integer-graded case). Multiple
vertices can be treated as one, direct sum with its dilations.

A homogeneous matrix is a polynomial in a multiplier on an
independent rank-one battery. Constants are any dilation-equivariant
arrow (tensored by identity of battery). Linear terms use the
multiplier and then an arrow of weight one (degree +1 in the
integer-graded case). Take sums and compositions. This includes
arbitrary rectangular matrices of such expressions (write as sum
of entries with constant projections and inclusions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac
namespace SpinFresh

variable {C N : Ac} [Tensor N]

structure Tone (C : Ac) where
  obj : C
  dil : ∀ n : ℕ, 0 < n → IsoA obj obj

def Even (X Z : Tone C) (a : Mor X.obj Z.obj) : Prop :=
  ∀ n h, a ≫ₐ (Z.dil n h).hom = (X.dil n h).hom ≫ₐ a

variable (S : SemiAct C N) {X Z R : Tone C} {Y : N}


def Step (X Z : Tone C) (f : Mor (S X.obj Y) Z.obj) : Prop :=
  ∀ n h, f ≫ₐ (Z.dil n h).hom = n • (S.map (X.dil n h).hom (aid Y) ≫ₐ f)

abbrev Family (Y : N) (X Z : C) :=
  ∀ v : Spigot Y, Mor (S X v.carrier) (S Z v.carrier)

/-- Homogeneous matrix. -/
inductive Test (S : SemiAct C N) (Y : N) :
    (X Z : Tone C) → Family S Y X.obj Z.obj → Prop
| const {X Z : Tone C} {a} (ha : Even X Z a) :
    Test S Y X Z (fun v => S.map a (aid v.carrier))
| lin {X Z : Tone C} {f} (hf : Step S X Z (Y := Y) f) :
    Test S Y X Z (fun v => S.insert v.val f)
| add {X Z : Tone C} {F G} (hf : Test S Y X Z F) (hg : Test S Y X Z G) :
    Test S Y X Z (fun v => F v + G v)
| seq {X Z R : Tone C} {F G} (hf : Test S Y X Z F) (hg : Test S Y Z R G) :
    Test S Y X R (fun v => F v ≫ₐ G v)

/-- Simultaneous maximality. -/
structure Spins [Abel C] (r : N → ℝ) (ℓ : Length C ℝ) (v : Spigot Y) : Prop where
  rank : r v.carrier = 1
  top {X Z F} : Test S Y X Z F → ∀ u : Spigot Y, r u.carrier = 1 →
    ℓ.rk (F u) ≤ ℓ.rk (F v)

end SpinFresh

end OAI.NumberTheory.Langlands.LatticeModifications
