module

public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Order.Hom.BoundedLattice

/-!
# An interface for invariant categorical averaging

Blends bounded families of objects according to a mean, carrying
homogeneous arrows (matrices supported on a single shifted diagonal).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

structure Rack (M : Type) (C : Ac) [Abel C] [Measured C] where
  get : M → C
  bounded : ∃ c, ∀ i, len C (get i) ≤ c

variable {M : Type} {C T : Ac} [Abel C] [Measured C] [Abel T] [Measured T]

instance : CoeFun (Rack M C) (fun _ => M → C) := ⟨Rack.get⟩

abbrev Rack.Arrows (X Y : Rack M C) (p : M → M) :=
  ∀ i, Mor (X i) (Y (p i))

abbrev Rack.Subs (X : Rack M C) := ∀ i, Sb (X i)

def Offset [Add M] (p : M → M) : Prop := ∃ a, ∀ i, p i = i + a

/-- `image` functorial for shifts by group elements.
Vertical subobject calculus (also yields horizontal calculus via
reindexing), with length obeying mean inequalities.
-/
structure Blend (M : Type) [Add M] (C T : Ac)
    [Abel C] [Measured C] [Abel T] [Measured T] where
  obj : Rack M C → T
  image (X Y : Rack M C) (p : M → M) : X.Arrows Y p → Mor (obj X) (obj Y)
  sub (X : Rack M C) : BoundedLatticeHom X.Subs (Sb (obj X))
  image_aid (X) : image X X (fun i => i) (fun _ => aid _) = aid _
  seq (X Y Z) {p q} (hp : Offset p) (hq : Offset q) (f g) :
    image X Y p f ≫ₐ image Y Z q g =
      image X Z (fun i => q (p i)) (fun i => f i ≫ₐ g (p i))
  ker_id (X Y f) :
    (image X Y (fun i => i) f).ker = sub X (fun i => (f i).ker)
  push_id (X Y f S) :
    (image X Y (fun i => i) f).push (sub X S) = sub Y (fun i => (f i).push (S i))
  compare (X Y : Rack M C) (S : X.Subs) (U : Y.Subs) (d : ℝ)
    (h : ∀ i, (len C).sb (S i) ≤ (len C).sb (U i) + d) :
    (len T).sb (sub X S) ≤ (len T).sb (sub Y U) + d

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
