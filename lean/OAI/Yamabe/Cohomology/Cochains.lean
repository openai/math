module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel

namespace OAI

/-!
# Unreduced Alexander–Spanier cochains

Rational-valued functions on nonempty finite strings of points, before imposing the germ
relation. Use all arities at once. The products and differential are simplest to implement
recursively in terms of the operation of prepending a point.
-/

public noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier

@[ext]
structure TupleCochain (X : Type*) where
  run : X → List X → ℚ

namespace TupleCochain

variable {X Y Z : Type*}

instance : Zero (TupleCochain X) := ⟨⟨0⟩⟩
instance : Add (TupleCochain X) := ⟨fun a b => ⟨a.run + b.run⟩⟩
instance : Neg (TupleCochain X) := ⟨fun a => ⟨-a.run⟩⟩
instance : Sub (TupleCochain X) := ⟨fun a b => ⟨a.run - b.run⟩⟩
instance : SMul ℕ (TupleCochain X) := ⟨fun r a => ⟨r • a.run⟩⟩
instance : SMul ℤ (TupleCochain X) := ⟨fun r a => ⟨r • a.run⟩⟩
instance : SMul ℚ (TupleCochain X) := ⟨fun r a => ⟨r • a.run⟩⟩

theorem run_injective : Function.Injective (run (X := X)) := by
  rintro ⟨_⟩ ⟨_⟩ rfl
  rfl

instance : AddCommGroup (TupleCochain X) := fast_instance%
  Function.Injective.addCommGroup run run_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℚ (TupleCochain X) := fast_instance%
  Function.Injective.module ℚ
    (M := X → List X → ℚ) ⟨⟨run, rfl⟩, fun _ _ => rfl⟩ run_injective (fun _ _ => rfl)

@[simp] lemma zero_run (x : X) (l) : (0 : TupleCochain X).run x l = 0 := rfl
@[simp] lemma add_run (a b : TupleCochain X) (x l) : (a+b).run x l = a.run x l + b.run x l := rfl
@[simp] lemma neg_run (a : TupleCochain X) (x l) : (-a).run x l = -a.run x l := rfl

@[simp] lemma sub_run (a b : TupleCochain X) (x l) : (a-b).run x l = a.run x l - b.run x l := rfl
@[simp] lemma smul_run (r : ℚ) (a : TupleCochain X) (x l) : (r • a).run x l = r * a.run x l := rfl

@[expose] def prepend (x : X) : TupleCochain X →ₗ[ℚ] TupleCochain X where
  toFun a := ⟨fun y l => a.run x (y :: l)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma run_cons (a : TupleCochain X) (x y l) : a.run x (y :: l) = (prepend x a).run y l := rfl

instance : One (TupleCochain X) := ⟨⟨fun _ l => if l.isEmpty then 1 else 0⟩⟩

lemma one_run (x : X) (l) : (1 : TupleCochain X).run x l = if l.isEmpty then 1 else 0 := rfl
@[simp] lemma one_run_nil (x : X) : (1 : TupleCochain X).run x [] = 1 := rfl
@[simp] lemma S_one (x : X) : prepend x 1 = 0 := rfl

@[expose] def mulAux (a b : TupleCochain X) (x : X) : List X → ℚ
  | [] => a.run x [] * b.run x []
  | y :: l => mulAux (prepend x a) b y l + a.run x [] * b.run x (y :: l)

instance : Mul (TupleCochain X) := ⟨fun a b => ⟨mulAux a b⟩⟩

@[simp] lemma mul_run_nil (a b : TupleCochain X) (x : X) :
    (a*b).run x [] = a.run x [] * b.run x [] := rfl

@[simp] lemma S_mul (x : X) (a b : TupleCochain X) :
    prepend x (a*b) = prepend x a * b + a.run x [] • prepend x b := rfl

lemma add_mul' (a b c : TupleCochain X) : (a+b)*c = a*c+b*c := by
  ext x l
  induction l generalizing x a b with
  | nil => simp [add_mul]
  | cons y l ih =>
    simp [run_cons, ih, add_smul]
    abel

lemma mul_add' (a b c : TupleCochain X) : a*(b+c)=a*b+a*c := by
  ext x l
  induction l generalizing x a with
  | nil => simp [mul_add]
  | cons y l ih =>
    simp [run_cons, ih]
    abel

lemma smul_mul' (r : ℚ) (a b : TupleCochain X) : (r • a)*b=r • (a*b) := by
  ext x l
  induction l generalizing x a with
  | nil => simp [mul_assoc]
  | cons y l ih =>
    simp [run_cons, ih, mul_add, mul_assoc]

lemma mul_smul' (r : ℚ) (a b : TupleCochain X) : a*(r • b)=r • (a*b) := by
  ext x l
  induction l generalizing x a with
  | nil => simp [mul_left_comm]
  | cons y l ih =>
    simp [run_cons, ih, mul_add, mul_left_comm]

lemma zero_mul' (a : TupleCochain X) : 0*a=0 := by
  ext x l
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    simp [run_cons, ih]

lemma mul_zero' (a : TupleCochain X) : a*0=0 := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih =>
    simp [run_cons, ih]

instance : Ring (TupleCochain X) where
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  left_distrib := mul_add'
  right_distrib := add_mul'
  one_mul a := by
    ext x l
    cases l <;> simp [run_cons, zero_mul']
  mul_one a := by
    ext x l
    induction l generalizing x a with
    | nil => simp
    | cons y l ih => simp [run_cons, ih]
  mul_assoc a b c := by
    ext x l
    induction l generalizing x a with
    | nil => simp [mul_assoc]
    | cons y l ih =>
      simp [run_cons, add_mul', smul_mul', ih, mul_assoc, add_assoc]
  natCast n := n • (1 : TupleCochain X)
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • (1 : TupleCochain X)
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc n := negSucc_zsmul _ _

instance : Algebra ℚ (TupleCochain X) :=
  Algebra.ofModule smul_mul' mul_smul'

@[expose] def eval (x : X) : TupleCochain X →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap { toFun a := a.run x [], map_add' _ _ := rfl, map_smul' _ _ := rfl }
    rfl (fun _ _ => rfl)

@[simp] lemma eval_eq (x : X) (a : TupleCochain X) : eval x a = a.run x [] := rfl

@[expose] def discreteₗ : (X → ℚ) →ₗ[ℚ] TupleCochain X where
  toFun f := ⟨fun x l => if l.isEmpty then f x else 0⟩
  map_add' _ _ := by
    ext x l; cases l
    · rfl
    exact (add_zero 0).symm
  map_smul' r _ := by
    ext x l; cases l
    · rfl
    exact (mul_zero r).symm

@[simp] lemma S_discreteₗ (x : X) (f) : prepend x (discreteₗ f) = 0 := rfl

@[expose] def discrete : (X → ℚ) →ₐ[ℚ] TupleCochain X :=
  AlgHom.ofLinearMap discreteₗ rfl (by
    intro f g
    ext x l
    cases l
    · rfl
    simp [run_cons])

lemma discrete_run (f : X → ℚ) (x l) :
    (discrete f).run x l = if l.isEmpty then f x else 0 := rfl

@[simp] lemma S_discrete (x : X) (f) : prepend x (discrete f) = 0 := rfl
@[simp] lemma discrete_run_nil (f : X → ℚ) (x) : (discrete f).run x [] = f x := rfl

lemma discrete_mul_run (f : X → ℚ) (a : TupleCochain X) (x l) :
    (discrete f * a).run x l = f x * a.run x l := by cases l <;> simp [run_cons]

@[expose] def pullₗ (f : X → Y) : TupleCochain Y →ₗ[ℚ] TupleCochain X where
  toFun a := ⟨fun x l => a.run (f x) (l.map f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma S_pullₗ (f : X → Y) (x a) :
    prepend x (pullₗ f a) = pullₗ f (prepend (f x) a) := rfl
@[simp] lemma pullₗ_nil (f : X → Y) (a x) :
    (pullₗ f a).run x [] = a.run (f x) [] := rfl

@[expose] def pull (f : X → Y) : TupleCochain Y →ₐ[ℚ] TupleCochain X :=
  AlgHom.ofLinearMap (pullₗ f)
    (by ext x l; cases l <;> simp [run_cons])
    (by
      intro a b
      ext x l
      induction l generalizing x a with
      | nil => rfl
      | cons y l ih => simp [run_cons, ih])

lemma pull_run (f : X → Y) (a x l) :
    (pull f a).run x l = a.run (f x) (l.map f) := rfl
@[simp] lemma S_pull (f : X → Y) (x a) :
    prepend x (pull f a) = pull f (prepend (f x) a) := rfl
@[simp] lemma pull_nil (f : X → Y) (a x) :
    (pull f a).run x [] = a.run (f x) [] := rfl

@[simp] lemma pull_id (a : TupleCochain X) : pull id a = a := by ext x l; simp [pull_run]
lemma pull_comp (g : Y → Z) (f : X → Y) (a : TupleCochain Z) :
    pull (g ∘ f) a = pull f (pull g a) := by ext x l; simp [pull_run]
@[simp] lemma pull_discrete (f : X → Y) (p : Y → ℚ) :
    pull f (discrete p) = discrete (p ∘ f) := by ext x l; simp [pull_run, discrete_run]

@[expose] def p (i : ℤ) : TupleCochain X →ₗ[ℚ] TupleCochain X where
  toFun a := ⟨fun x l => if i = l.length then a.run x l else 0⟩
  map_add' _ _ := by
    ext x l
    simp only [add_run]
    split <;> simp
  map_smul' _ _ := by
    ext x l
    simp only [smul_run, RingHom.id_apply]
    split <;> simp

lemma p_run (i : ℤ) (a : TupleCochain X) (x l) :
    (p i a).run x l = if i = l.length then a.run x l else 0 := rfl

lemma pull_p (f : X → Y) (i a) : pull f (p i a) = p i (pull f a) := by
  ext x l; simp [pull_run, p_run]

@[expose] def σₗ : TupleCochain X →ₗ[ℚ] TupleCochain X where
  toFun a := ⟨fun x l => (-1)^l.length * a.run x l⟩
  map_add' _ _ := by ext x l; exact mul_add _ _ _
  map_smul' _ _ := by ext x l; exact mul_left_comm _ _ _

lemma σₗ_run (a : TupleCochain X) (x l) :
    (σₗ a).run x l = (-1)^l.length * a.run x l := rfl

@[simp] lemma σₗ_nil (a : TupleCochain X) (x) : (σₗ a).run x [] = a.run x [] := by simp [σₗ_run]
@[simp] lemma S_σₗ (x : X) (a) : prepend x (σₗ a) = -σₗ (prepend x a) := by
  ext y l
  rw [← run_cons]
  simp [σₗ_run, pow_succ, ← run_cons]

@[expose] def σ : TupleCochain X →ₐ[ℚ] TupleCochain X :=
  AlgHom.ofLinearMap σₗ (by ext x l; cases l <;> simp [run_cons]) (by
    intro a b
    ext x l
    induction l generalizing x a with
    | nil => simp
    | cons y l ih =>
      simp [run_cons, ih]
      abel)

lemma σ_run (a : TupleCochain X) (x l) :
    (σ a).run x l = (-1)^l.length * a.run x l := rfl

@[simp] lemma σ_nil (a : TupleCochain X) (x) : (σ a).run x [] = a.run x [] := σₗ_nil _ _
@[simp] lemma S_σ (x : X) (a) : prepend x (σ a) = -σ (prepend x a) := S_σₗ _ _

lemma pull_σ (f : X → Y) (a) : pull f (σ a) = σ (pull f a) := by
  ext x l; simp [pull_run, σ_run]

private def dAux (a : TupleCochain X) (x : X) : List X → ℚ
  | [] => 0
  | y :: l => a.run y l - a.run x [] * (1 : TupleCochain X).run y l - dAux (prepend x a) y l

private def dAux' (a : TupleCochain X) : TupleCochain X := ⟨dAux a⟩
@[simp] private lemma dAux'_nil (x : X) (a) : (dAux' a).run x [] = 0 := rfl
@[simp] private lemma S_dAux' (x : X) (a) :
    prepend x (dAux' a) = a - a.run x [] • 1 - dAux' (prepend x a) := rfl

def d : TupleCochain X →ₗ[ℚ] TupleCochain X where
  toFun := dAux'
  map_add' a b := by
    ext x l
    induction l generalizing x a b with
    | nil => simp
    | cons y l ih => simp [run_cons, ih, add_mul]; abel
  map_smul' r a := by
    rw [RingHom.id_apply]
    ext x l
    induction l generalizing x a with
    | nil => simp
    | cons y l ih => simp [run_cons, ih, mul_sub, mul_assoc]

@[simp] lemma d_nil (x : X) (a) : (d a).run x [] = 0 := dAux'_nil _ _
@[simp] lemma S_d (x : X) (a) :
    prepend x (d a) = a - a.run x [] • 1 - d (prepend x a) := S_dAux' _ _

lemma pull_d (f : X → Y) (a) : pull f (d a) = d (pull f a) := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih => simp [run_cons, ih]

@[simp] lemma d_one : d (1 : TupleCochain X) = 0 := by ext x l; cases l <;> simp [run_cons]

@[simp] lemma d_d (a : TupleCochain X) : d (d a) = 0 := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih => simp [run_cons, ih]

lemma d_σ (a : TupleCochain X) : d (σ a) = -σ (d a) := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih => simp [run_cons, ih]; abel

lemma d_mul (a b : TupleCochain X) : d (a * b) = d a * b + σ a * d b := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih =>
    simp [run_cons, sub_mul, ih, mul_assoc, mul_sub]
    abel

lemma p_nil (i : ℤ) (a : TupleCochain X) (x) :
    (p i a).run x [] = if i = 0 then a.run x [] else 0 := p_run ..

@[simp] lemma S_p (x : X) (i : ℤ) (a) : prepend x (p i a) = p (i-1) (prepend x a) := by
  ext y l; rw [← run_cons, p_run, p_run]
  simp [run_cons, sub_eq_iff_eq_add]

lemma p_one (i : ℤ) : p i (1 : TupleCochain X) = if i = 0 then 1 else 0 := by
  ext x l; split <;> cases l <;> simp_all [run_cons, p_nil]

lemma d_p (i : ℤ) (a : TupleCochain X) : d (p i a) = p (i+1) (d a) := by
  ext x l
  induction l generalizing x i a <;> simp [run_cons, *, p_one, p_nil]

lemma p_p (i j : ℤ) (a : TupleCochain X) :
    p i (p j a) = if i = j then p i a else 0 := by
  ext x l
  by_cases h : i = l.length
  · subst i
    split <;> simp_all [p_run, eq_comm]
  · split <;> simp [p_run, h]

@[simp] lemma σ_σ (a : TupleCochain X) : σ (σ a) = a := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih => simp [run_cons, ih]

lemma p_σ (i : ℤ) (a : TupleCochain X) : p i (σ a) = σ (p i a) := by
  ext x l; simp [p_run, σ_run]

lemma σ_p (i : ℤ) (a : TupleCochain X) : σ (p i a) = ((-1 : ℚ)^i) • p i a := by
  ext x l; simp [σ_run, p_run]; aesop

lemma p_zero_eq (a : TupleCochain X) : p 0 a = discrete (fun x => a.run x []) := by
  ext x l; cases l <;> simp [p_run, discrete_run]; omega

lemma p_neg_index {i : ℤ} (hi : i < 0) (a : TupleCochain X) : p i a = 0 := by
  ext x l
  simp [p_run, show i ≠ l.length by omega]

lemma p_mul_left (i j : ℤ) (a b : TupleCochain X) :
    p i (p j a * b) = p j a * p (i-j) b := by
  ext x l
  induction l generalizing x i j a with
  | nil =>
    by_cases h : j = 0 <;> simp [p_nil, h]
  | cons y l ih =>
    simp [run_cons, ih, p_nil]
    by_cases h : j = 0 <;> simp [h]

lemma p_mul_right (i j : ℤ) (a b : TupleCochain X) :
    p i (a * p j b) = p (i-j) a * p j b := by
  ext x l
  induction l generalizing x i a with
  | nil => by_cases h : j = 0 <;> simp [p_nil, h]
  | cons y l ih =>
    simp [run_cons, ih, p_nil, p_p, sub_right_comm]
    by_cases h : i = j <;> simp [h, sub_eq_zero]

@[expose] def vanish (a : TupleCochain X) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ l, (∀ y ∈ l, y ∈ s) → a.run x l = 0

lemma vanish_iff (a : TupleCochain X) (s : Set X) :
    a.vanish s ↔ pull ((↑) : s → X) a = 0 := by
  constructor
  · intro h
    ext x l
    rw [pull_run, zero_run]
    apply h x x.property
    simp
    exact fun _ h _ => h
  · intro h x hx l hl
    let l' : List s := l.pmap (fun y hy => ⟨y,hy⟩) hl
    have h' := congrArg (fun a => run a ⟨x,hx⟩ l') h
    simpa [pull_run, l', List.map_pmap] using h'

end TupleCochain

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
