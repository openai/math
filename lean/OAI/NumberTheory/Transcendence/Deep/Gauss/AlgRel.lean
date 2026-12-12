module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Base change of compatible relations

A compact API for comparing sections in different fibers of a
finite free algebra (or, more generally, sections over two base
rings). Works with partially defined evaluation maps and with
subalgebras. Typical example: rel s t means s is a convergent
series at some fixed value, with evaluation t.
-/

@[expose] public section
noncomputable section

open Module TensorProduct

namespace OAI.NumberTheory.Transcendence

/-- Relation compatible with algebra operations; equivalently, a
subalgebra of the product. -/
structure AlgRel (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] where
  rel : S → T → Prop
  add {x x' y y'} : rel x y → rel x' y' → rel (x + x') (y + y')
  mul {x x' y y'} : rel x y → rel x' y' → rel (x * x') (y * y')
  algebraMap (r : R) : rel (algebraMap R S r) (algebraMap R T r)

namespace AlgRel

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]
  (D : AlgRel R S T)

theorem zero : D.rel 0 0 := by simpa using D.algebraMap 0

theorem one : D.rel 1 1 := by simpa using D.algebraMap 1

variable {x x' : S} {y y' : T} {ι : Type*}

theorem smul (r : R) (h : D.rel x y) : D.rel (r • x) (r • y) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact D.mul (D.algebraMap _) h

theorem neg (h : D.rel x y) : D.rel (-x) (-y) := by
  simpa using D.smul (-1) h

theorem sub (h : D.rel x y) (g : D.rel x' y') : D.rel (x - x') (y - y') := by
  simp only [sub_eq_add_neg]
  exact D.add h (D.neg g)

theorem pow (h : D.rel x y) (n : ℕ) : D.rel (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp [D.one]
  | succ n ih => rw [pow_succ, pow_succ]; exact D.mul ih h

theorem sum {s : Finset ι} {f : ι → S} {g : ι → T}
    (h : ∀ i ∈ s, D.rel (f i) (g i)) :
    D.rel (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact D.add (h _ (Finset.mem_insert_self ..)) (ih fun j hj ↦ h _ (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {f : ι → S} {g : ι → T}
    (h : ∀ i ∈ s, D.rel (f i) (g i)) :
    D.rel (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact D.mul (h _ (Finset.mem_insert_self ..)) (ih fun j hj ↦ h _ (Finset.mem_insert_of_mem hj))

/-- Graph. -/
def graph : Subalgebra R (S × T) where
  carrier := {p | D.rel p.1 p.2}
  add_mem' := D.add
  mul_mem' := D.mul
  algebraMap_mem' := D.algebraMap

theorem mem_graph : (x, y) ∈ D.graph ↔ D.rel x y := Iff.rfl

/-- First projection. -/
def domain : Subalgebra R S where
  carrier := {x | ∃ y, D.rel x y}
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, D.add h g⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, D.mul h g⟩
  algebraMap_mem' r := ⟨_, D.algebraMap r⟩

theorem mem_domain : x ∈ D.domain ↔ ∃ y, D.rel x y := Iff.rfl

/-- Subalgebra viewed as a relation (equality on the subalgebra). -/
def diagonal (U : Subalgebra R S) : AlgRel R S S where
  rel x y := x ∈ U ∧ y = x
  add h g := ⟨U.add_mem h.1 g.1, congrArg₂ _ h.2 g.2⟩
  mul h g := ⟨U.mul_mem h.1 g.1, congrArg₂ _ h.2 g.2⟩
  algebraMap r := ⟨U.algebraMap_mem r, rfl⟩

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The induced relation on base changes of A. -/
inductive Tensor : S ⊗[R] A → T ⊗[R] A → Prop
| tmul {s t} (h : D.rel s t) (a : A) : Tensor (s ⊗ₜ a) (t ⊗ₜ a)
| add {s t s' t'} (h : Tensor s t) (g : Tensor s' t') : Tensor (s + s') (t + t')

variable {s s' : S ⊗[R] A} {t t' : T ⊗[R] A}

theorem Tensor.mul (h : D.Tensor s t) (g : D.Tensor s' t') :
    D.Tensor (s * s') (t * t') := by
  induction h with
  | add _ _ ih ih' =>
    rw [add_mul, add_mul]
    exact ih.add ih'
  | tmul h a =>
    induction g with
    | add _ _ ih ih' =>
      rw [mul_add, mul_add]
      exact ih.add ih'
    | tmul g b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact .tmul (D.mul h g) (a * b)

variable (A) in
/-- Induced compatible relation. -/
def tensor : AlgRel R (S ⊗[R] A) (T ⊗[R] A) where
  rel := D.Tensor
  add := Tensor.add
  mul := Tensor.mul D
  algebraMap r := .tmul (D.algebraMap r) (1 : A)

theorem tensor_tmul (h : D.rel x y) (a : A) :
    (D.tensor A).rel (x ⊗ₜ a) (y ⊗ₜ a) := Tensor.tmul h a

variable (b : Basis ι R A)

theorem repr (h : (D.tensor A).rel s t) (i : ι) :
    D.rel ((b.baseChange S).repr s i) ((b.baseChange T).repr t i) := by
  change D.Tensor _ _ at h
  induction h with
  | tmul h a =>
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul]
    exact D.smul _ h
  | add _ _ ih ih' =>
    simp only [map_add, Finsupp.add_apply]
    exact D.add ih ih'

variable [Fintype ι]

theorem sum_tmul_repr (s : S ⊗[R] A) :
    ∑ i, ((b.baseChange S).repr s i) ⊗ₜ[R] b i = s := by
  simpa [smul_tmul'] using (b.baseChange S).sum_repr s

theorem tensor_iff :
    (D.tensor A).rel s t ↔ ∀ i, D.rel ((b.baseChange S).repr s i) ((b.baseChange T).repr t i) := by
  refine ⟨fun h ↦ D.repr b h, fun h ↦ ?_⟩
  rw [← sum_tmul_repr b s, ← sum_tmul_repr b t]
  exact (D.tensor A).sum (fun i _ ↦ D.tensor_tmul (h i) (b i))

theorem tensor_of_repr (t : ι → T) (h : ∀ i, D.rel ((b.baseChange S).repr s i) (t i)) :
    (D.tensor A).rel s (∑ i, t i ⊗ₜ b i) := by
  rw [← sum_tmul_repr b s]
  exact (D.tensor A).sum (fun i _ ↦ D.tensor_tmul (h i) (b i))

theorem mem_tensor_domain :
    s ∈ (D.tensor A).domain ↔ ∀ i, (b.baseChange S).repr s i ∈ D.domain := by
  simp only [mem_domain]
  constructor
  · rintro ⟨t, h⟩ i; exact ⟨_, D.repr b h i⟩
  · intro h
    choose t ht using h
    exact ⟨_, D.tensor_of_repr b t ht⟩

theorem leftMulMatrix [DecidableEq ι] (h : (D.tensor A).rel s t) (i j : ι) :
    D.rel (Algebra.leftMulMatrix (b.baseChange S) s i j)
      (Algebra.leftMulMatrix (b.baseChange T) t i j) := by
  simp only [Algebra.leftMulMatrix_eq_repr_mul, Basis.baseChange_apply]
  exact D.repr b ((D.tensor A).mul h (D.tensor_tmul D.one _)) i

omit [Fintype ι] in
include b in
theorem tensor_unique (hu : ∀ ⦃x y y'⦄, D.rel x y → D.rel x y' → y = y')
    (h : (D.tensor A).rel s t) (g : (D.tensor A).rel s t') : t = t' :=
  (b.baseChange T).repr.injective (Finsupp.ext fun i ↦ hu (D.repr b h i) (D.repr b g i))

end AlgRel
end OAI.NumberTheory.Transcendence
