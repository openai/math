module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Comparison
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Arms (paper 6)

Interface between the curve-theoretic source of comparisons, the loop gate, and
the arithmetic exchange proof. An `Arm` is a comparison equipped with a family
of elementary "loop actions", and additional modular data for transporting
sheet labels across embeddings.

Ultimately we need comparisons assembled by tensor products and sums. They
have loop actions coming from *a single factor each*, embedded in a bigger
matrix space; simultaneously we embed the modular position groups. To permit
a loop-gate proof independent of the precise details of the assembly, we give
the notion `Repeat` and ask for the gate for a primitive loop uniformly for
every `Repeat`.

Every construction, including the modular data, is made over a single base
number field `K`, enlarged at the outset to contain the fields for all the
relevant curves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField Arith
open scoped Matrix

/-! ## Repetition of an action -/

section
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Expand a matrix action faithfully, using individual entries and constants.
Think of repeating the action in several blocks, and identity on the rest.
We ask separately for the few relevant properties, to simplify composition.
Index sets `n m` are graded by `a b`. -/
structure Repeat (a : n → ℕ) (b : m → ℕ) where
  /-- Lift the action to the larger space. -/
  lift : ∀ {R : Type} [CommRing R], Matrix n n R → Matrix m m R
  /-- Each entry either agrees with the identity matrix, or copies an entry. -/
  entry (i j : m) :
    (∀ {R : Type} [CommRing R] (M : Matrix n n R), lift M i j = (1 : Matrix m m R) i j) ∨
    (∃ k l, ∀ {R : Type} [CommRing R] (M : Matrix n n R), lift M i j = M k l)
  lift_one {R : Type} [CommRing R] : lift (1 : Matrix n n R) = 1
  lift_mul {R : Type} [CommRing R] (M N : Matrix n n R) : lift (M * N) = lift M * lift N
  lift_injective {R : Type} [CommRing R] : Function.Injective (lift (R := R))
  lift_tri {R : Type} [CommRing R] {M : Matrix n n R} :
    M.BlockUnitriangular a → (lift M).BlockUnitriangular b

namespace Repeat

variable {a : n → ℕ} {b : m → ℕ} (r : Repeat a b) {R S : Type} [CommRing R] [CommRing S]

attribute [simp] lift_one

lemma lift_map (M : Matrix n n R) {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) :
    r.lift (M.map f) = (r.lift M).map f := by
  ext i j
  rw [Matrix.map_apply]
  obtain h|⟨k,l,h⟩ := r.entry i j
  · rw [h, h, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  · rw [h, h, Matrix.map_apply]

def liftHom : Matrix n n R →* Matrix m m R where
  toFun := r.lift
  map_one' := r.lift_one
  map_mul' := r.lift_mul

lemma isUnit_lift {M : Matrix n n R} (h : IsUnit M) : IsUnit (r.lift M) :=
  h.map r.liftHom

lemma lift_inv {M : Matrix n n R} (h : IsUnit M) : r.lift M⁻¹ = (r.lift M)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← r.lift_mul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h), r.lift_one]

/-- Group embedding. -/
def liftGL : GL n R →* GL m R := Units.map r.liftHom

@[simp] lemma coe_liftGL (M : GL n R) :
    (r.liftGL M : Matrix m m R) = r.lift (M : Matrix n n R) := rfl

lemma liftGL_injective : Function.Injective (r.liftGL (R := R)) := by
  intro x y h
  replace h := congrArg (fun z : GL m R => (z : Matrix m m R)) h
  exact Units.ext (r.lift_injective h)

end Repeat
end

/-! ## Arms -/

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

/-- Loop armament on a comparison. The orbit span under words lets the exchange
synthesize arbitrary integral phase translations; the unit vectors alone
would not in general span. The underlying action notion is matrix-theoretic:
no algebra structure or Hopf operations are required. -/
structure Arm where
  cmp : Comparison K n
  /-- Reverse length grading (so loops act strictly upper-unitriangular). -/
  grade : n → ℕ
  tri (v) : (cmp.mat v).BlockTriangular grade
  /-- Each archimedean place has a collection of elementary loops (integer matrices). -/
  loop : InfinitePlace K → Set (Matrix n n ℤ)
  loop_tri {v g} : g ∈ loop v → g.BlockUnitriangular grade
  loop_inv {v g} : g ∈ loop v → g⁻¹ ∈ loop v
  /-- Modular orientation from the high embedding (taken as inclusion, over v)
  to the low σ; only used for σ fixing i. -/
  orient (v : InfinitePlace K) (σ : qbar →+* ℂ) (t : ℕ) [NeZero t] :
    Matrix n n (ZMod t)
  orient_unit (v σ t) [NeZero t] : IsUnit (orient v σ t)
  orient_high (v t) [NeZero t] : orient v (algebraMap qbar ℂ) t = 1
  /-- A set of "unit" vectors. -/
  units : Set (n → ℤ)
  fixed {a} : a ∈ units → ∀ v, cmp.mat v *ᵥ (fun j => (a j : ℂ)) = fun j => (a j : ℂ)
  orient_fixed {a} : a ∈ units → ∀ v σ t [NeZero t],
    orient v σ t *ᵥ (fun j => (a j : ZMod t)) = fun j => (a j : ZMod t)
  /-- Span under loop words, integrally. We allow the loop set to be empty
  (useful to realize trivial comparisons). -/
  span (v) : Submodule.span ℤ {x : n → ℤ |
      ∃ l : List (Matrix n n ℤ), (∀ g ∈ l, g ∈ loop v) ∧
      ∃ a ∈ units, l.prod *ᵥ a = x} = ⊤

variable {K n} {m : Type} [Fintype m] [DecidableEq m]

/-- A repetition respecting comparison of matrix actions and orientation. -/
structure ArmRepeat (A : Arm K n) (B : Arm K m) extends Repeat A.grade B.grade where
  lift_cmp (v M) : lift (A.cmp.mat v * M * (A.cmp.mat v)⁻¹) =
    B.cmp.mat v * lift M * (B.cmp.mat v)⁻¹
  /-- Transporting low sheet labels back to the high frame commutes with lifting. -/
  lift_orient (v σ t) [NeZero t] (M) :
    lift ((A.orient v σ t)⁻¹ * M * A.orient v σ t) =
      (B.orient v σ t)⁻¹ * lift M * B.orient v σ t

lemma Arm.conj_tri (A : Arm K n) (v : InfinitePlace K) {M : Matrix n n ℂ}
    (h : M.BlockUnitriangular A.grade) :
    (A.cmp.mat v * M * (A.cmp.mat v)⁻¹).BlockUnitriangular A.grade :=
  h.conj (A.tri v) (A.cmp.unit v)

/-- Class of primitive arms (possibly depending on base field and orientation). -/
structure ArmClass where
  mem : ∀ {K : Type} [Field K] [NumberField K], RootI K →
        ∀ {n : Type} [Fintype n] [DecidableEq n], Arm K n → Prop

def ArmClass.Le (P Q : ArmClass) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n] {A : Arm K n},
    P.mem i A → Q.mem i A

variable [NumberField K]

/-- Each loop action is obtained from a primitive action by repetition.
Phrasing the assemblage condition this way hides the construction tree. -/
def Arm.Lifted (A : Arm K n) (P : ArmClass) (i : RootI K) : Prop :=
  ∀ ⦃v g⦄, g ∈ A.loop v →
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
      (B : Arm K d) (_ : P.mem i B) (r : ArmRepeat B A),
      ∃ g' ∈ B.loop v, r.lift g' = g

/-- Archimedean entry field, including base-field scalars. -/
def Comparison.entryField (c : Comparison K n) (i : RootI K) (v : InfinitePlace K) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (i.embedding v) ∪ {z | ∃ k l, c.mat v k l = z})

/-- A primitive complex value captured uniformly: there is a number field
`k ⊆ ℂ` such that whenever the embedding under consideration includes `k`
in its image, some primitive arm has that value in its entry field.
For curves we can work over this single `k`, pulling back the indexing
of comparisons along the field embedding rather than geometrically base-changing. -/
def Generates (P : ArmClass) (z : ℂ) : Prop :=
  ∃ k : IntermediateField ℚ ℂ, NumberField k ∧
    ∀ (K : Type) [Field K] [NumberField K] (i : RootI K) (v : InfinitePlace K)
      (f : k →+* K), (∀ x, i.embedding v (f x) = (x : ℂ)) →
      ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
        (A : Arm K d), P.mem i A ∧ z ∈ A.cmp.entryField i v

omit [DecidableEq n] in
lemma Comparison.entry_mem (c : Comparison K n) (i : RootI K) (v : InfinitePlace K) (k l : n) :
    c.mat v k l ∈ c.entryField i v :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨k,l,rfl⟩)

end OAI.NumberTheory.Transcendence.CurvePeriods
