module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.IntermediateField.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective)

section

variable {R n : Type*} [CommSemiring R] [Fintype n]

/-- Matrix convenience wrapper for invariance of a submodule. -/
def MatStable (A : Matrix n n R) (S : Submodule R (n → R)) : Prop :=
  ∀ ⦃v⦄, v ∈ S → A *ᵥ v ∈ S

lemma matStable_iff (A : Matrix n n R) (S : Submodule R (n → R)) :
    MatStable A S ↔ S ∈ Module.End.invtSubmodule A.mulVecLin := Iff.rfl

end

/-- A framed comparison system. The Betti realization is `n → ℚ`, the de Rham realization
`n → K`, and their complexifications identified by `P`. Also, one has extra operators
`T i` on the complex Betti realization. -/
@[ext]
structure RSys (K : IntermediateField ℚ ℂ) (I : Type*) (n : Type)
    [DecidableEq n] [Fintype n] where
  /-- Comparison (Betti to de Rham). -/
  P : GL n ℂ
  /-- Operators. -/
  T : I → GL n ℂ

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)

/-! ## Morphisms, subobjects, subquotients -/

/-- Transport a matrix between the two Betti realizations to the de Rham side. -/
def dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  Y.P.val * f * (X.P⁻¹).val

/-- Morphism from X to Y (written on the complex Betti side).
Rational, rational over K on the de Rham side, and intertwining the operators.
We use the field automorphism test for rationality; see the `Groups.Affine` files. -/
structure IsHom (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  rat_dR : IsRationalPoint K (X.dR Y f)
  comm (i : I) : f * (X.T i).val = (Y.T i).val * f

/-- Transport of a complex Betti subspace to the de Rham side. -/
def dRSub (S : Submodule ℂ (n → ℂ)) : Submodule ℂ (n → ℂ) :=
  S.map X.P.val.mulVecLin

/-- Subspace defining a subobject: defined over ℚ, its transport defined over K, and
stable under the operators. -/
structure IsSub (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  defined_dR : DefinedOver K (SetLike.coe (X.dRSub S))
  stable (i : I) : MatStable (X.T i).val S

/-- X is a subquotient of Y: a quotient of some subobject of Y.
Use e.g. `⟨.of idx, Z, i, p, ...⟩` to insert a witness. -/
def Subquotient : Prop :=
  ∃ (u : FI) (Z : RSys K I u) (i : Matrix m u ℂ) (p : Matrix n u ℂ),
    Z.IsHom Y i ∧ Injective i.mulVec ∧ Z.IsHom X p ∧ Surjective p.mulVec

/-! ## Tensor operations -/

variable (K I n) in
/-- Trivial system. -/
@[simps]
def trivialSys : RSys K I n where
  P := 1
  T _ := 1

variable (K I) in
/-- Unit system. -/
@[simps]
def unit : RSys K I Unit where
  P := 1
  T _ := 1

/-- Direct sum. -/
@[simps]
def sum : RSys K I (n ⊕ m) where
  P := glSum (X.P, Y.P)
  T i := glSum (X.T i, Y.T i)

/-- Tensor product. -/
@[simps]
def tens : RSys K I (n × m) where
  P := glTens (X.P, Y.P)
  T i := glTens (X.T i, Y.T i)

/-- Dual. -/
@[simps]
def dual : RSys K I n where
  P := glDual X.P
  T i := glDual (X.T i)

/-- Interpretation of tensor expressions. -/
@[simps]
def eval (e : TensorExpr) : RSys K I (e.idx n) where
  P := e.eval X.P
  T i := e.eval (X.T i)

lemma eval_x : X.eval .x = X := rfl

lemma eval_one : X.eval .one = unit K I := rfl

lemma eval_plus (e f : TensorExpr) :
    X.eval (e.plus f) = (X.eval e).sum (X.eval f) := rfl

lemma eval_tens (e f : TensorExpr) :
    X.eval (e.tens f) = (X.eval e).tens (X.eval f) := rfl

lemma eval_dual (e : TensorExpr) :
    X.eval e.dual = (X.eval e).dual := rfl

/-- X is a subquotient of a tensor construction on Y. -/
def GeneratedBy : Prop :=
  ∃ e : TensorExpr, X.Subquotient (Y.eval e)

/-! ## Other operations -/

/-- Reindex coordinates. -/
@[simps]
def reindex (e : n ≃ m) : RSys K I m where
  P := glReindex e X.P
  T i := glReindex e (X.T i)

/-- Change frames. `b`, `d` take old coordinates to new; `b` on the Betti side, `d` on
the de Rham side. This gives an isomorphic system if they are rational over ℚ and K
respectively. -/
@[simps]
def changeFrames (b d : GL n ℂ) : RSys K I n where
  P := d * X.P * b⁻¹
  T i := b * X.T i * b⁻¹

/-- Change base field and indices. Typically used with K ≤ L. -/
@[simps]
def restrict (L : IntermediateField ℚ ℂ) {J : Type*} (r : J → I) : RSys L J n where
  P := X.P
  T j := X.T (r j)

/-! ## Predicates on systems -/

variable (K I) in
/-- Predicates on systems. -/
abbrev Pred :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a], RSys K I a → Prop

/-- Closed under tensor constructions and subquotients. -/
structure Pred.TensorClosed (p : Pred K I) : Prop where
  unit : p (unit K I)
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p A.dual
  subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p B → A.Subquotient B → p A

/-- Closure of a class of systems under tensor constructions and subquotients. -/
inductive Pred.Generate (p : Pred K I) : Pred K I where
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p.Generate A
  | unit : p.Generate (unit K I)
  | sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.sum B)
  | tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.tens B)
  | dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p.Generate A → p.Generate A.dual
  | subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate B → A.Subquotient B → p.Generate A

namespace Pred

variable {X Y}

lemma tensorClosed_generate (p : Pred K I) : p.Generate.TensorClosed where
  unit := .unit
  sum := .sum
  tens := .tens
  dual := .dual
  subquotient := .subquotient

variable {p q : Pred K I}

lemma le_generate (p : Pred K I) : p ≤ p.Generate :=
  fun _ _ _ _ h => Generate.of h

lemma generate_le (h : p ≤ q) (hq : q.TensorClosed) : p.Generate ≤ q := by
  intro a _ _ X hX
  induction hX with
  | of hX => exact h _ _ _ _ hX
  | unit => exact hq.unit
  | sum _ _ ih jh => exact hq.sum ih jh
  | tens _ _ ih jh => exact hq.tens ih jh
  | dual _ ih => exact hq.dual ih
  | subquotient _ hsub ih => exact hq.subquotient ih hsub

lemma TensorClosed.eval (hp : p.TensorClosed) (hX : p X) (e : TensorExpr) :
    p (X.eval e) := by
  induction e with
  | x => exact hX
  | one => exact hp.unit
  | plus _ _ ih jh => exact hp.sum ih jh
  | tens _ _ ih jh => exact hp.tens ih jh
  | dual _ ih => exact hp.dual ih

lemma TensorClosed.generatedBy (hp : p.TensorClosed) (hY : p Y) (h : X.GeneratedBy Y) :
    p X := by
  obtain ⟨e, he⟩ := h
  exact hp.subquotient (hp.eval hY e) he

end Pred

/-! ## Groups, torsors -/

/-- The comparison jump at σ (especially, for σ fixing K). -/
def jump (σ : GalC) : GL n ℂ :=
  X.P⁻¹ * twist σ X.P

/-- Index type for generators. -/
abbrev Gen (K : IntermediateField ℚ ℂ) (I : Type*) :=
  I ⊕ {σ : GalC // Fixes σ K}

/-- Common-indexed family of generators (for the rational Zariski closure). -/
def gen : Gen K I → GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)

@[simp]
lemma gen_inl (i : I) : X.gen (.inl i) = X.T i := rfl

@[simp]
lemma gen_inr (σ : {σ : GalC // Fixes σ K}) : X.gen (.inr σ) = X.jump σ.val := rfl

/-- The smallest algebraic subgroup defined over ℚ containing all the operators
and all the comparison jumps over K. -/
def «group» : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range X.gen)

/-- Right comparison torsor. -/
def torsor : Set (GL n ℂ) :=
  {q | X.P⁻¹ * q ∈ X.group}

/-- The comparison is generic on the comparison torsor over K (i.e., its locus over K
is exactly that torsor). -/
def Generic : Prop :=
  zClosureOver K {X.P} = X.torsor

lemma gen_mem_group (i : Gen K I) : X.gen i ∈ X.group :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)

lemma T_mem_group (i : I) : X.T i ∈ X.group :=
  X.gen_mem_group (.inl i)

lemma jump_mem_group {σ : GalC} (hσ : Fixes σ K) : X.jump σ ∈ X.group :=
  X.gen_mem_group (.inr ⟨σ, hσ⟩)

lemma zClosed_group : ZClosed (SetLike.coe X.group) :=
  zClosed_zSubgroupClosureOver ..

lemma definedOver_group : DefinedOver ℚ (SetLike.coe X.group) :=
  definedOver_zSubgroupClosureOver ℚ _

lemma group_minimal {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (h : ∀ i, X.gen i ∈ G) :
    X.group ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ

lemma group_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) (hj : ∀ σ, Fixes σ K → X.jump σ ∈ G) :
    X.group ≤ G :=
  X.group_minimal hG hQ (Sum.rec hT (fun σ => hj σ.val σ.property))

/-- Generators as elements of the group. -/
def genElt (i : Gen K I) : X.group :=
  ⟨X.gen i, X.gen_mem_group i⟩

@[simp]
lemma genElt_val (i : Gen K I) : (X.genElt i).val = X.gen i := rfl

lemma mem_torsor {q : GL n ℂ} : q ∈ X.torsor ↔ X.P⁻¹ * q ∈ X.group := Iff.rfl

lemma P_mem_torsor : X.P ∈ X.torsor := by
  rw [mem_torsor, inv_mul_cancel]
  exact X.group.one_mem

lemma P_mul_mem_torsor (g : GL n ℂ) : X.P * g ∈ X.torsor ↔ g ∈ X.group := by
  rw [mem_torsor, inv_mul_cancel_left]

lemma torsor_eq_image : X.torsor = (X.P * ·) '' SetLike.coe X.group := by
  ext q
  exact ⟨fun h => ⟨_, (X.mem_torsor.mp h), mul_inv_cancel_left ..⟩, by
    rintro ⟨_, hg, rfl⟩
    exact (X.P_mul_mem_torsor _).mpr hg⟩

end RSys

end OAI.NumberTheory.Transcendence.Groups
