module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Bounded functions for local comparison near a point

There is no topology required on the
index set. Simple wrapper using `BoundedContinuousFunction`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open scoped BoundedContinuousFunction

def Plain (X : Type) := X

instance (X : Type) : TopologicalSpace (Plain X) := ⊥
instance (X : Type) : DiscreteTopology (Plain X) := ⟨rfl⟩
instance (X : Type) [Nonempty X] : Nonempty (Plain X) := inferInstanceAs (Nonempty X)

/-- Bounded functions. -/
def Row (X B : Type) [NormedCommRing B] : Type :=
  Plain X →ᵇ B

namespace Row

variable {X B : Type} [NormedCommRing B]

instance : NormedCommRing (Row X B) :=
  inferInstanceAs (NormedCommRing (Plain X →ᵇ B))

instance : FunLike (Row X B) X B :=
  inferInstanceAs (FunLike (Plain X →ᵇ B) (Plain X) B)

instance [CompleteSpace B] : CompleteSpace (Row X B) :=
  inferInstanceAs (CompleteSpace (Plain X →ᵇ B))

instance [Nonempty X] [NormOneClass B] : NormOneClass (Row X B) :=
  inferInstanceAs (NormOneClass (Plain X →ᵇ B))

@[ext] lemma ext {f g : Row X B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

/-- A bounded function gives a row. -/
def of (f : X → B) {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) : Row X B :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (α := Plain X) f c h

@[simp] lemma of_apply (f : X → B) {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) (x : X) :
    of f h x = f x := rfl

section
variable (f g : Row X B) (x : X)

@[simp] lemma zero_apply : (0 : Row X B) x = 0 := rfl
@[simp] lemma one_apply : (1 : Row X B) x = 1 := rfl
@[simp] lemma add_apply : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply : (-f) x = -(f x) := rfl
@[simp] lemma sub_apply : (f - g) x = f x - g x := rfl
@[simp] lemma mul_apply : (f * g) x = f x * g x := rfl
@[simp] lemma pow_apply (n : ℕ) : (f ^ n) x = f x ^ n := rfl

lemma le : ‖f x‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (α := Plain X) f x

end

lemma bound {f : Row X B} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c) : ‖f‖ ≤ c :=
  (BoundedContinuousFunction.norm_le (α := Plain X) hc).mpr h

lemma bound' [Nonempty X] {f : Row X B} {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) : ‖f‖ ≤ c :=
  bound ((norm_nonneg _).trans (h (Classical.ofNonempty))) h

open IsUltrametricDist in
instance [IsUltrametricDist B] : IsUltrametricDist (Row X B) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro f g
  apply bound (by positivity)
  intro x
  exact (norm_add_le_max ..).trans (max_le_max (f.le x) (g.le x))

def const : B →+* Row X B where
  toFun b := of (fun _ => b) fun _ => le_rfl
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma const_apply (b : B) (x : X) : const b x = b := rfl

section
variable {R : Type} [NormedCommRing R] [Algebra R B] [IsBoundedSMul R B]

instance : Algebra R (Row X B) where
  toSMul := inferInstanceAs (SMul R (Plain X →ᵇ B))
  algebraMap := const.comp (algebraMap R B)
  commutes' _ _ := mul_comm ..
  smul_def' a f := ext fun x => Algebra.smul_def a (f x)

instance : IsBoundedSMul R (Row X B) :=
  inferInstanceAs (IsBoundedSMul R (Plain X →ᵇ B))

instance : IsScalarTower R B (Row X B) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma algebra_apply (r : R) (x : X) : algebraMap R (Row X B) r x = algebraMap R B r := rfl

@[simp] lemma smul_apply (r : R) (f : Row X B) (x : X) : (r • f) x = r • f x := rfl

end

instance {K : Type} [NormedField K] [NormedAlgebra K B] : NormedAlgebra K (Row X B) where
  norm_smul_le := norm_smul_le

@[simp] lemma base_apply (b : B) (x : X) : algebraMap B (Row X B) b x = b := rfl

def eval (x : X) : Row X B →ₐ[B] B where
  toFun f := f x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma eval_apply (x : X) (f : Row X B) : eval x f = f x := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Row X B) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Row X B) (x : X) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x :=
  map_prod (eval x) f s

variable {Y : Type}

/-- Pull back along any function. -/
def pull (q : Y → X) : Row X B →ₐ[B] Row Y B where
  toFun f := of (f ∘ q) fun _ => f.le _
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma pull_apply (q : Y → X) (f : Row X B) (y : Y) :
    pull q f y = f (q y) := rfl

lemma pull_le (q : Y → X) (f : Row X B) : ‖pull q f‖ ≤ ‖f‖ :=
  bound (norm_nonneg _) fun _ => f.le _

lemma continuous_eval (x : X) : Continuous (fun f : Row X B => f x) :=
  AddMonoidHomClass.continuous_of_bound (eval x) 1 fun f => by simpa using f.le x

lemma continuous_pull (q : Y → X) : Continuous (pull (B := B) q) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by simpa using pull_le q f

open Function

lemma norm_pull {q : Y → X} (hq : Surjective q) (f : Row X B) :
    ‖pull q f‖ = ‖f‖ := by
  apply le_antisymm (pull_le ..)
  apply bound (norm_nonneg _)
  rintro x
  obtain ⟨y, rfl⟩ := hq x
  exact (pull q f).le y

lemma isometry_pull {q : Y → X} (hq : Surjective q) :
    Isometry (pull (B := B) q) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_pull hq)

/-- Factor through a quotient of sets. -/
lemma factor {q : Y → X} (hq : Surjective q) (f : Row Y B)
    (h : ∀ y z, q y = q z → f y = f z) :
    ∃ g, pull q g = f := by
  choose i hi using hq
  exact ⟨pull i f, ext fun _ => h _ _ (hi _)⟩

variable {B' : Type} [NormedCommRing B']

/-- Pull back, then apply a norm-nonincreasing map. -/
def act (q : Y → X) (g : B →+* B') (hg : ∀ b, ‖g b‖ ≤ ‖b‖) :
    Row X B →+* Row Y B' where
  toFun f := of (g ∘ f ∘ q) fun _ => (hg _).trans (f.le _)
  map_one' := ext fun _ => map_one g
  map_zero' := ext fun _ => map_zero g
  map_add' _ _ := ext fun _ => map_add g _ _
  map_mul' _ _ := ext fun _ => map_mul g _ _

@[simp] lemma act_apply (q : Y → X) (g : B →+* B') (hg) (f : Row X B) (y : Y) :
    act q g hg f y = g (f (q y)) := rfl

lemma act_le (q : Y → X) (g : B →+* B') (hg) (f : Row X B) :
    ‖act q g hg f‖ ≤ ‖f‖ :=
  bound (norm_nonneg _) fun _ => (hg _).trans (f.le _)

lemma continuous_act (q : Y → X) (g : B →+* B') (hg) : Continuous (act q g hg) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by simpa using act_le q g hg f

end Row
