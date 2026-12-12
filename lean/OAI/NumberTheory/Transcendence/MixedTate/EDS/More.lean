module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Lie
public import Mathlib.Algebra.CharP.Two

/-!
# More tensor-algebra tools
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

variable {k α β : Type*} [CommRing k]
variable {p : List α → Prop} {P : T k α}
variable {M : Type*} [AddCommMonoid M] [Module k M]

/-! ## Recursing on the first letter -/

/-- Prescribe a linear map by value at the empty word and a family of
linear maps on the tails. -/
def casesHead (c : M) (f : α → T k α →ₗ[k] M) : T k α →ₗ[k] M :=
  lift fun
    | [] => c
    | a::w => f a (W k w)

@[simp] lemma casesHead_one (c : M) (f : α → T k α →ₗ[k] M) :
    casesHead c f 1 = c := by
  rw [← W_nil, casesHead, lift_W]

@[simp] lemma casesHead_left (c : M) (f : α → T k α →ₗ[k] M) (a : α) (P) :
    casesHead c f (X k a * P) = f a P := by
  induction P using induct with
  | word => rw [← W_cons, casesHead, lift_W]
  | _ => simp [*, mul_add]

/-- Left coefficient extraction. -/
def res (a : α) : T k α →ₗ[k] T k α := by
  classical
  exact casesHead 0 fun b => if b = a then .id else 0

@[simp] lemma res_one (a : α) : res a (1 : T k α) = 0 :=
  casesHead_one _ _

@[simp] lemma res_left [DecidableEq α] (a b : α) (P : T k α) :
    res a (X k b * P) = if b = a then P else 0 := by
  by_cases e : b = a <;> simp [res, e]

@[simp] lemma coeff_res (a : α) (P : T k α) (w) : res a P w = P (a::w) := by
  classical
  induction P using induct_left with
  | letter b => by_cases e : b = a <;> simp [e]
  | _ => simp [*]

lemma On.tail (hp : On p P) (a : α) : On (fun w => p (a::w)) (res a P) :=
  fun w hw => hp _ (by simpa using hw)

@[elab_as_elim]
lemma residual_induction {motive : T k α → Prop} (P : T k α)
    (zero : motive 0)
    (step : ∀ P, (∀ a, motive (res a P)) → motive P) :
    motive P := by
  obtain ⟨n,h⟩ : ∃ n, On (fun w => w.length < n) P := by
    obtain ⟨n,h⟩ := bounded List.length P
    exact ⟨n+1,h.mono (fun _ => Nat.lt_succ_of_le)⟩
  induction n generalizing P with
  | zero =>
    rw [h.eq_zero (by simp)]
    exact zero
  | succ n ih =>
    exact step _ (fun a => ih _ ((h.tail a).mono (by simp)))

lemma On.all (P : T k α) : On (fun _ => True) P := fun _ _ => trivial

lemma On.image (hp : On p P) (f : T k α →ₗ[k] T k β) {q : List β → Prop}
    (h : ∀ w, p w → On q (f (W k w))) : On q (f P) :=
  hp.mem ((space _ q).comap f) h

instance (n) [CharP k n] : CharP (T k α) n where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff k]
    constructor
    · intro h; simpa using congrArg (subLetters (fun _ => (0 : k))) h
    · intro h; simpa using congrArg (algebraMap k (T k α)) h

/-! ## Binary alphabet -/

abbrev A : T k Bool := X k false
abbrev B : T k Bool := X k true

def assign {R : Type*} [Semiring R] [Algebra k R] (a b : R) : T k Bool →ₐ[k] R :=
  subLetters fun i => bif i then b else a

section
variable {R : Type*} [Semiring R] [Algebra k R]

@[simp] lemma assign_A (a b : R) : assign a b (X k false) = a := subLetters_X ..

@[simp] lemma assign_B (a b : R) : assign a b (X k true) = b := subLetters_X ..

lemma agree_AB (f g : T k Bool →ₐ[k] R) (ha : f A = g A) (hb : f B = g B) (P) :
    f P = g P := by
  obtain rfl : f = g := alg_ext (by rintro (_|_) <;> assumption)
  rfl

end

lemma IsLie.assign_map {P : T k Bool} (h : IsLie P) {a b : T k α}
    (ha : IsLie a) (hb : IsLie b) : IsLie (assign a b P) :=
  h.map _ (by rintro (_|_) <;> simp [ha,hb])

section char_two
variable {R : Type*} [Ring R] [CharP R 2]

lemma br (x y : R) : ⁅x,y⁆ = x*y + y*x := by
  simp [Ring.lie_def, sub_eq_add_neg, CharTwo.neg_eq]

lemma br_symm (x y : R) : ⁅x,y⁆ = ⁅y,x⁆ := by rw [br, br, add_comm]

end char_two

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
