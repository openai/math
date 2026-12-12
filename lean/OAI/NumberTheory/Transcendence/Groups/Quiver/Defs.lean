module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Tensor quivers: local spanning problem

Quiver representation in matrix form; with unit & product vertices and Künneth
inclusions. We give hypotheses for comparing:

* all operators (coherent endomorphisms of the quiver representation);
* tensorial ones (e.g., gauge transformations).

The central assertion is that every operator, on any finite tuple, belongs to
the linear span of tensorial operators. It is formulated in `LocalSpan` for
later assembly.

The axioms allow Künneth maps that are only injective (with image preserved
by all operators). No monoidal category axioms are needed. We ask that the
Künneth maps fit into certain commutative diagrams of intertwiners, expressing
naturality, symmetry, associativity and unitality; nothing about the
intertwiners themselves being isomorphisms, natural, compatible with one
another, etc.

This interface is for applications such as comparing Nori diagram categories,
where the quiver typically has many vertices. It is enough for a countable
subfamily to dominate all vertices by embeddings; for instance, one may have countability up
to isomorphism. We assume that every *tensorial* operator is invertible.

## Idea of proof of local spanning

For an operator `g`, we know how it acts on each tensor product, via Künneth.
For fixed vertex `v` and two indices `i,j` there, form a new operator by slicing:
on `w`, take the `i,j` block of this action on `v⊗w`. Write `S(v,i,j)` for the
linear map on operator space thus obtained. These "shifts" all commute, and
the matrices with these entries themselves satisfy all tensorial constraints,
over the commutative algebra of shifts. Thus we can bring Tannakian ideas to
bear by algebraic group geometry (Cartier) on finite tuples.
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker

/-- Data for the local spanning theorem over ℂ. See `TensorQuiver.Coherent`
for the compatibility laws. -/
structure TensorQuiver (V : Type*) where
  /-- Coordinate indices. -/
  d : V → FI
  /-- The arrows are given directly as matrices. -/
  arr (v w : V) : Matrix (d w) (d v) ℂ → Prop
  /-- Unit vertex. -/
  unit : V
  /-- Product vertex. -/
  prod : V → V → V
  /-- Tensor product inclusion. -/
  incl (v w : V) : Matrix (d (prod v w)) (d v × d w) ℂ

namespace TensorQuiver

variable {V : Type u} (Q : TensorQuiver V)

/-- Families of matrices. -/
abbrev Family := ∀ v, Matrix (Q.d v) (Q.d v) ℂ

/-- Coherent along arrows. -/
structure IsOp (g : Q.Family) : Prop where
  comm (v w : V) (a : Matrix (Q.d w) (Q.d v) ℂ) :
    Q.arr v w a → g w * a = a * g v

/-- Intertwines all operators (not only the tensorial ones). -/
def Intertwines (v w : V) (f : Matrix (Q.d w) (Q.d v) ℂ) : Prop :=
  ∀ g, Q.IsOp g → g w * f = f * g v

lemma arr_intertwines (v w : V) (a : Matrix (Q.d w) (Q.d v) ℂ) (ha : Q.arr v w a) :
    Q.Intertwines v w a :=
  fun _ hg => hg.comm v w a ha

/-- Respects unit and tensor products as well. -/
structure IsTensor (g : Q.Family) : Prop extends Q.IsOp g where
  unit : g Q.unit = 1
  prod (v w : V) :
    g (Q.prod v w) * Q.incl v w = Q.incl v w * (g v ⊗ₖ g w)

/-- Every tensorial operator is invertible on every vertex. -/
def Nondegenerate : Prop :=
  ∀ g, Q.IsTensor g → ∀ v, IsUnit (g v)

/-- A countable subfamily of vertices such that every vertex has an injective
intertwiner into some vertex in that subfamily. -/
def CountablyCovered : Prop :=
  ∃ s : Set V, s.Countable ∧
    ∀ v, ∃ w ∈ s, ∃ f, Q.Intertwines v w f ∧ Function.Injective f.mulVec

/-- Families of invertible matrices. -/
abbrev GLFamily := ∀ v, GL (Q.d v) ℂ

/-- Family of invertible matrices is tensorial. -/
def IsTensorGL (g : Q.GLFamily) : Prop :=
  Q.IsTensor fun v => (g v).val

/-- Possible invertible tensorial values on a tuple. -/
def image {ι : Type} (v : ι → V) : Set (∀ i, GL (Q.d (v i)) ℂ) :=
  (fun g i => g (v i)) '' {g | Q.IsTensorGL g}

/-- Triple tensor product inclusion, right bracketing. -/
def right (u v w : V) :
    Matrix (Q.d (Q.prod u (Q.prod v w))) (Q.d u × Q.d v × Q.d w) ℂ :=
  Q.incl _ _ * (1 ⊗ₖ Q.incl v w)

/-- Triple tensor product inclusion, left bracketing (with columns reindexed). -/
def left (u v w : V) :
    Matrix (Q.d (Q.prod (Q.prod u v) w)) (Q.d u × Q.d v × Q.d w) ℂ :=
  (Q.incl _ _ * (Q.incl u v ⊗ₖ (1 : Matrix (Q.d w) (Q.d w) ℂ))).submatrix id
    (Equiv.prodAssoc _ _ _).symm

/-- Unit, product inclusions and compatibility hypotheses. -/
structure Coherent : Prop where
  unit_unique : Nonempty (Unique (Q.d Q.unit))
  unit (v : V) (e : Q.d Q.unit) :
    Q.Intertwines v (Q.prod Q.unit v) ((Q.incl Q.unit v).submatrix id (e,·))
  injective (v w : V) : Function.Injective (Q.incl v w).mulVec
  stable (v w : V) (g : Q.Family) : Q.IsOp g →
    ∃ b, g (Q.prod v w) * Q.incl v w = Q.incl v w * b
  natural (u v w : V) (a : Matrix (Q.d w) (Q.d v) ℂ) : Q.arr v w a →
    ∃ f, Q.Intertwines (Q.prod u v) (Q.prod u w) f ∧
      f * Q.incl u v = Q.incl u w * (1 ⊗ₖ a)
  symmetry (v w : V) :
    ∃ f, Q.Intertwines (Q.prod v w) (Q.prod w v) f ∧
      f * Q.incl v w = (Q.incl w v).submatrix id Prod.swap
  assoc (u v w : V) :
    ∃ f, Q.Intertwines (Q.prod u (Q.prod v w)) (Q.prod (Q.prod u v) w) f ∧
      f * Q.right u v w = Q.left u v w

/-- Local spanning theorem (and closedness of finite projections). -/
class LocalSpan : Prop where
  /-- On every finite tuple, an operator agrees with some linear combination of
  invertible tensorial operators. -/
  span {V : Type u} (Q : TensorQuiver V) :
    Q.Coherent → Q.CountablyCovered → Q.Nondegenerate →
    ∀ g, Q.IsOp g → ∀ {ι : Type} [Finite ι] (v : ι → V),
      (fun i => g (v i)) ∈
        Submodule.span ℂ ((fun h i => (h i).val) '' Q.image v)
  zClosed {V : Type u} (Q : TensorQuiver V) {ι : Type} [Finite ι] (v : ι → V) :
    ZClosed (Q.image v)
  definedOver {V : Type u} (Q : TensorQuiver V) (K : Type) [Field K] [Algebra K ℂ]
    {ι : Type} (v : ι → V) :
    (∀ x y a, Q.arr x y a → IsRationalPoint K a) →
    (∀ x y, IsRationalPoint K (Q.incl x y)) →
    DefinedOver K (Q.image v)

section

variable [LocalSpan.{u}]
variable (hQ : Q.Coherent) (hc : Q.CountablyCovered) (hn : Q.Nondegenerate)
include hQ hc hn

/-- Test a finite linear condition on invertible tensorial operators. -/
lemma test_linear {ι : Type} [Finite ι] (v : ι → V)
    (P : (∀ i, Matrix (Q.d (v i)) (Q.d (v i)) ℂ) → Prop) (zero : P 0)
    (tensor : ∀ h, Q.IsTensorGL h → P (fun i => (h (v i)).val))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (g : Q.Family) (hg : Q.IsOp g) :
    P (fun i => g (v i)) := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero
    (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (LocalSpan.span Q hQ hc hn g hg v)
  rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  exact tensor h hh

lemma intertwines_of_tensor (v w : V) (f : Matrix (Q.d w) (Q.d v) ℂ)
    (hf : ∀ g, Q.IsTensorGL g → (g w).val * f = f * (g v).val) :
    Q.Intertwines v w f := by
  let vw (b : Bool) := cond b w v
  change Matrix (Q.d (vw true)) (Q.d (vw false)) ℂ at f
  apply Q.test_linear hQ hc hn vw (fun x => x true * f = f * x false) _ hf
  · intro x y hx hy
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_mul, Matrix.mul_add, hx, hy]
  · intro c x hx
    rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, hx]
  · simp

end

end TensorQuiver

end OAI.NumberTheory.Transcendence.Groups
