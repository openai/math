module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Abstract echo for staircase projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac


open Filter

variable {C : Ac.{0}} [Tensor C]

/-- Return mechanism for a countable diagram of batteries found to finite depths.
Constants may involve any wires. This is a small fragment of the concrete diagonal
return used to build it. `Frame X X'` links a sequence of wires to representatives
on return. Each arrow between framed sequences becomes an arrow between the returned
wires: this correspondence is written `Link`. All commutations are interpreted
eventually on return. We include only the operations needed for the applications here. -/
structure Echo (r : C → ℝ) where
  I : Type
  u : Filter I
  proper : u.NeBot
  countable : CountableInterFilter u
  Frame : (ℕ → C) → (I → C) → Type
  diag (X : C) : Frame (fun _ => X) (fun _ => X)
  mul : ∀ {X X' Y Y'}, Frame X X' → Frame Y Y' →
    Frame (fun n => X n ⊗ₒ Y n) (fun i => X' i ⊗ₒ Y' i)
  Link : ∀ {X X' Y Y'}, Frame X X' → Frame Y Y' →
    (∀ n, Mor (X n) (Y n)) → (∀ i, Mor (X' i) (Y' i)) → Prop
  battery : ∀ (X : ℕ → C), (∀ n, r (X n) = 1) → ∃ (X' : I → C) (_ : Frame X X'),
    ∀ᶠ i in u, r (X' i) = 1
  arrow : ∀ {X X' Y Y'} (x : Frame X X') (y : Frame Y Y') f, ∃ f', Link x y f f'
  equal : ∀ {X X' Y Y'} {x : Frame X X'} {y : Frame Y Y'} {f f' g g'},
    Link x y f f' → Link x y g g' →
      (∀ᶠ n in atTop, f n = g n) → ∀ᶠ i in u, f' i = g' i
  ident : ∀ {X X'} (x : Frame X X'), Link x x (fun _ => aid _) (fun _ => aid _)
  zero : ∀ {X X' Y Y'} (x : Frame X X') (y : Frame Y Y'), Link x y (fun _ => 0) (fun _ => 0)
  seq : ∀ {X X' Y Y' Z Z'} {x : Frame X X'} {y : Frame Y Y'} {z : Frame Z Z'} {f f' g g'},
    Link x y f f' → Link y z g g' →
      Link x z (fun n => f n ≫ₐ g n) (fun i => f' i ≫ₐ g' i)
  tensor : ∀ {X X' Y Y' Z Z' W W'} {x : Frame X X'} {y : Frame Y Y'} {z : Frame Z Z'}
    {w : Frame W W'} {f f' g g'}, Link x y f f' → Link z w g g' →
      Link (mul x z) (mul y w) (fun n => f n ⊗ₐ g n) (fun i => f' i ⊗ₐ g' i)
  assoc : ∀ {X X' Y Y' Z Z'} (x : Frame X X') (y : Frame Y Y') (z : Frame Z Z'),
    Link (mul (mul x y) z) (mul x (mul y z))
      (fun _ => (tAssoc ..).hom) (fun _ => (tAssoc ..).hom)
  pair : ∀ {X Y Z W : C} (f : Mor (X ⊗ₒ Y) (Z ⊗ₒ W)),
    Link (mul (diag X) (diag Y)) (mul (diag Z) (diag W)) (fun _ => f) (fun _ => f)

attribute [instance] Echo.proper Echo.countable

end OAI.NumberTheory.Langlands.Transverse
