module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# Coordinate paths on a torus

The active coordinate set starts empty and gains each coordinate in order.
Afterward the path removes a distinguished coordinate `V` and, on the arc,
removes `W` as well. Inactive coordinates are set to zero in logarithmic
coordinates and to one in multiplicative coordinates.

Products of the assigned monoid elements describe transport along the path.
A change of coordinates at each active set telescopes in the path product.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths

open Finset

/-- A coordinate activation or one of the two distinguished removals. -/
inductive PathStep (Q : Type)
  | log (q : Q) (m : Finset Q)
  | v
  | w
  deriving DecidableEq, Fintype

variable {Q : Type}

/-- The unique coordinate that a step can change. -/
def PathStep.dir (V W : Q) : PathStep Q → Q
  | .log q _ => q
  | .v => V
  | .w => W

/-- Select the supplied value on each removal step and use zero on coordinate activations. -/
def PathStep.selectExceptional {A : Type*} [Zero A] (a b : A) : PathStep Q → A
  | .log _ _ => 0
  | .v => a
  | .w => b

/-- The second distinguished removal is available only on the arc. -/
def PathStep.Allowed (arc : Bool) (e : PathStep Q) : Prop := e = .w → arc = true

variable [DecidableEq Q] {A : Type*}

/-- Restrict additive coordinates to the active set by extending by zero. -/
def mask [Zero A] (m : Finset Q) (x : Q → A) (q : Q) : A :=
  if q ∈ m then x q else 0

/-- Restrict multiplicative coordinates to the active set by extending by one. -/
def maskOne [One A] (m : Finset Q) (x : Q → A) (q : Q) : A :=
  if q ∈ m then x q else 1

variable {G H : Type*} [Monoid G] [Monoid H]

/-- The ordered product for the activation of the coordinates in the list. -/
def coordinateProduct (g : PathStep Q → G) : List Q → G
  | [] => 1
  | q :: qs => g (.log q qs.toFinset) * coordinateProduct g qs

variable [Fintype Q] (V W : Q)

/-- The product through the removal of `V`, before the optional removal of `W`. -/
def prefixProduct (g : PathStep Q → G) : G :=
  g .v * coordinateProduct g univ.toList

def PathStep.src : PathStep Q → Finset Q
  | .log _ m => m
  | .v => univ
  | .w => univ.erase V

def PathStep.dst : PathStep Q → Finset Q
  | .log q m => insert q m
  | .v => univ.erase V
  | .w => (univ.erase V).erase W

lemma PathStep.mem_src_iff_mem_dst (e : PathStep Q) {q : Q} (h : q ≠ e.dir V W) :
    q ∈ e.src V ↔ q ∈ e.dst V W := by
  cases e <;> dsimp [dir] at h <;> simp [src, dst, h]

lemma PathStep.mask_eq [Zero A] (e : PathStep Q) (x : Q → A) {q : Q} (h : q ≠ e.dir V W) :
    mask (e.src V) x q = mask (e.dst V W) x q := by
  simp only [mask, e.mem_src_iff_mem_dst V W h]

lemma prefixProduct_mem (p : G → Prop) (one : p 1) (mul : ∀ a b, p a → p b → p (a * b))
    (g : PathStep Q → G) (ok : ∀ e, e ≠ .w → p (g e)) : p (prefixProduct g) := by
  suffices h : ∀ l, p (coordinateProduct g l) from mul _ _ (ok _ (by simp)) (h _)
  intro l
  induction l with
  | nil => exact one
  | cons q qs ih => exact mul _ _ (ok _ (by simp)) ih

lemma map_prefixProduct (f : G → H) (one : f 1 = 1) (mul : ∀ a b, f (a * b) = f a * f b)
    (g : PathStep Q → G) :
    f (prefixProduct g) = prefixProduct (fun e => f (g e)) := by
  unfold prefixProduct
  rw [mul]
  congr 1
  generalize (univ : Finset Q).toList = l
  induction l with
  | nil => exact one
  | cons q qs ih => rw [coordinateProduct, coordinateProduct, mul, ih]

lemma telescope_prefixProduct (g h : PathStep Q → G) (r : Finset Q → G)
    (rel : ∀ e, e ≠ .w → h e * r (e.src V) = r (e.dst V W) * g e) :
    prefixProduct h * r ∅ = r (univ.erase V) * prefixProduct g := by
  have step (l : List Q) :
      coordinateProduct h l * r ∅ = r l.toFinset * coordinateProduct g l := by
    induction l with
    | nil => simp [coordinateProduct]
    | cons q qs ih =>
      rw [coordinateProduct, coordinateProduct, mul_assoc, ih, ← mul_assoc, List.toFinset_cons]
      change h _ * r ((PathStep.log q qs.toFinset).src V) * _ = _
      rw [rel _ (by simp), mul_assoc]
      rfl
  unfold prefixProduct
  rw [mul_assoc, step, ← mul_assoc, toList_toFinset]
  change h _ * r (PathStep.v.src V) * _ = _
  rw [rel _ (by simp), mul_assoc]
  rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
