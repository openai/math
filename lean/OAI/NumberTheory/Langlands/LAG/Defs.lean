module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.Tactic.FunProp

/-!
# Coordinate-algebra approach to linear algebraic groups

We work with point sets and coordinate functions (rather than schemes).
The main applications are over an algebraically closed field of characteristic zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

/-- A point set equipped with a separating coordinate algebra. -/
class Coord (k : Type) (X : Type*) [Field k] where
  /-- The coordinate algebra, as a subalgebra of functions. -/
  algebra : Subalgebra k (X → k)
  /-- Coordinates separate points. -/
  separates {x y : X} : (∀ f ∈ algebra, f x = f y) → x = y

/-- The coordinate algebra. -/
abbrev coord (k : Type) (X : Type*) [Field k] [Coord k X] : Subalgebra k (X → k) :=
  Coord.algebra

variable (k : Type) [Field k]

section

variable {X Y : Type*} [Coord k X] [Coord k Y]

/-- A map is regular if it pulls coordinates back to coordinates. -/
@[fun_prop] def Regular (f : X → Y) : Prop :=
  ∀ ⦃p : Y → k⦄, p ∈ coord k Y → p ∘ f ∈ coord k X

/-- Zariski closure of a subset. -/
def zClosure (s : Set X) : Set X :=
  {x | ∀ ⦃p : X → k⦄, p ∈ coord k X → (∀ y ∈ s, p y = 0) → p x = 0}

/-- Zariski closed subset. -/
def ZClosed (s : Set X) : Prop := zClosure k s ⊆ s

/-- Zariski dense subset. -/
def ZDense (s : Set X) : Prop := zClosure k s = Set.univ

/-- Zariski irreducible subset. -/
structure ZIrred (s : Set X) : Prop where
  nonempty : s.Nonempty
  subset_or : ∀ {a b : Set X}, ZClosed k a → ZClosed k b →
    s ⊆ a ∪ b → s ⊆ a ∨ s ⊆ b

/-- Evaluation at a point. -/
def point (x : X) : coord k X →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ => k) x).comp (coord k X).val

/-- Affine variety.

For a not necessarily algebraically closed field we require finite type, coordinates
separating points, and that all k-points appear. By design the coordinate ring is
always reduced and with dense set of k-points.
-/
class Affine (X : Type*) [Coord k X] : Prop where
  fg : (coord k X).FG
  point_surjective : Function.Surjective (point k (X := X))

end

/-- Pullback on functions. -/
def precomp {X Y : Type*} (f : X → Y) : (Y → k) →ₐ[k] (X → k) :=
  AlgHom.pi fun x => Pi.evalAlgHom k (fun _ => k) (f x)

/-- The induced coordinate system. -/
@[instance_reducible]
def Coord.induced {X Y : Type*} [Coord k Y] (f : X → Y)
    (hf : Function.Injective f) : Coord k X where
  algebra := (coord k Y).map (precomp k f)
  separates h := hf (Coord.separates (k := k) fun p hp => h _ ⟨p, hp, rfl⟩)

instance : Coord k k where
  algebra := Algebra.adjoin k {id}
  separates h := h id (Algebra.subset_adjoin (Set.mem_singleton _))

instance {X : Type*} [Coord k X] {p : X → Prop} : Coord k (Subtype p) :=
  Coord.induced k Subtype.val Subtype.val_injective

instance {X Y : Type*} [Coord k X] [Coord k Y] : Coord k (X × Y) where
  algebra := (coord k X).map (precomp k Prod.fst) ⊔ (coord k Y).map (precomp k Prod.snd)
  separates h := Prod.ext
    (Coord.separates (k := k) fun p hp =>
      h _ (SetLike.le_def.mp le_sup_left ⟨p, hp, rfl⟩))
    (Coord.separates (k := k) fun p hp =>
      h _ (SetLike.le_def.mp le_sup_right ⟨p, hp, rfl⟩))

instance {ι : Type*} {X : ι → Type*} [∀ i, Coord k (X i)] : Coord k (∀ i, X i) where
  algebra := ⨆ i, (coord k (X i)).map (precomp k (fun x => x i))
  separates h := funext fun i => Coord.separates (k := k) fun p hp =>
    h _ (SetLike.le_def.mp (le_iSup _ i) ⟨p, hp, rfl⟩)

instance {X : Type*} [Monoid X] [Coord k X] : Coord k Xˣ :=
  Coord.induced k (fun x => (x.val, x⁻¹.val)) fun _ _ h => Units.ext (congrArg Prod.fst h)

/-- Regular multiplication. -/
class RegularMul (M : Type*) [Mul M] [Coord k M] : Prop where
  mul : Regular k (fun g : M × M => g.1 * g.2)

/-- Regularity of group operations. We separate this from affineness
so that it is available also on not necessarily closed subgroups. -/
class RegularGroup (G : Type*) [Group G] [Coord k G] : Prop extends RegularMul k G where
  inv : Regular k (fun g : G => g⁻¹)

end OAI.NumberTheory.Langlands.LAG
