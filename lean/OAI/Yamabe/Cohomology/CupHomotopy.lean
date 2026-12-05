module
public import OAI.Yamabe.Cohomology.Cochains
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.BilinearMap

namespace OAI

/-!
# Cup commutation

On raw Alexander-Spanier cochains the cup product is graded commutative up to
a natural homotopy, the cup-1 product. Use a recursive definition inserting
one cochain into the other.
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TupleCochain

noncomputable section

variable {X Y : Type*}

private def hAux (a b : TupleCochain X) (x : X) : List X → ℚ
  | [] => (σ a * prepend x b).run x []
  | y :: l => (σ a * prepend x b).run x (y :: l) - hAux (σ a) (prepend x b) y l

private def h (a b : TupleCochain X) : TupleCochain X := ⟨hAux a b⟩

@[simp] private lemma h_nil (a b : TupleCochain X) (x) :
    (h a b).run x [] = (σ a * prepend x b).run x [] := rfl

@[simp] private lemma S_h (a b : TupleCochain X) (x) :
    prepend x (h a b) = prepend x (σ a * prepend x b) - h (σ a) (prepend x b) := rfl

/-- The raw cup-1 homotopy. -/
public def cupOne : TupleCochain X →ₗ[ℚ] TupleCochain X →ₗ[ℚ] TupleCochain X :=
  LinearMap.mk₂ ℚ h
    (by
      intro a b c
      ext x l
      induction l generalizing x a b c with
      | nil => simp [add_mul]
      | cons y l ih => simp [run_cons, ih, add_mul]; abel)
    (by
      intro r a b
      ext x l
      induction l generalizing x a b with
      | nil => simp
      | cons y l ih => simp [run_cons, ih, mul_sub, mul_add])
    (by
      intro a b c
      ext x l
      induction l generalizing x a b c with
      | nil => simp [mul_add]
      | cons y l ih => simp [run_cons, ih, mul_add]; abel)
    (by
      intro r a b
      ext x l
      induction l generalizing x a b with
      | nil => simp
      | cons y l ih => simp [run_cons, ih, mul_sub, mul_add])

private lemma c_nil (a b : TupleCochain X) (x) :
    (cupOne a b).run x [] = (σ a * prepend x b).run x [] := rfl

private lemma S_c (a b : TupleCochain X) (x) :
    prepend x (cupOne a b) = prepend x (σ a * prepend x b) - cupOne (σ a) (prepend x b) := rfl

public theorem pull_cupOne (f : X → Y) (a b : TupleCochain Y) :
    pull f (cupOne a b) = cupOne (pull f a) (pull f b) := by
  ext x l
  induction l generalizing x a b with
  | nil => simp [c_nil]
  | cons y l ih =>
    rw [run_cons, run_cons, S_pull, S_c, S_c, map_sub, ← S_pull, map_mul]
    simp only [pull_σ, sub_run, ih, S_pull]

@[simp] private lemma c_one (a : TupleCochain X) : cupOne a 1 = 0 := by
  ext x l; cases l <;> simp [run_cons, c_nil, S_c]

private def rev (a b : TupleCochain X) :=
  a * b - (d (cupOne a b) + cupOne (d a) b + cupOne (σ a) (d b))

private lemma rev_nil (a b : TupleCochain X) (x) :
    (rev a b).run x [] = (b*a).run x [] := by simp [rev, c_nil, mul_comm]

private lemma d_S (x : X) (a : TupleCochain X) :
    d (prepend x a) = a - a.run x [] • 1 - prepend x (d a) := by rw [S_d]; abel

private lemma S_rev (x : X) (a b : TupleCochain X) :
    prepend x (rev a b) = rev (σ a) (prepend x b) + b.run x [] • prepend x a := by
  unfold rev
  rw [map_sub, map_add, map_add, S_d, c_nil, S_c, S_c, S_c]
  rw [map_sub, d_S, d_mul, d_σ, S_d x b]
  simp [-S_mul, -S_d, mul_sub]
  abel

private def signed (a b : TupleCochain X) :=
  b * a - (1/2 : ℚ) • ((b - σ b)*(a - σ a))

private lemma S_signed (x : X) (a b : TupleCochain X) :
    prepend x (signed a b) = signed (σ a) (prepend x b) + b.run x [] • prepend x a := by
  simp [signed, sub_mul, mul_sub]
  module

private lemma rev_eq (a b : TupleCochain X) : rev a b = signed a b := by
  ext x l
  induction l generalizing x a b with
  | nil => simp [rev_nil, signed]
  | cons y l ih => simp [run_cons, S_rev, S_signed, ih]

public theorem d_cupOne (a b : TupleCochain X) :
    d (cupOne a b) + cupOne (d a) b + cupOne (σ a) (d b) =
      a * b - b * a + (1/2 : ℚ) • ((b - σ b)*(a - σ a)) := by
  have := rev_eq a b
  unfold rev signed at this
  exact (sub_sub_cancel (a*b) _).symm.trans (by rw [this]; abel)

end
end Yamabe.Cohomology.AlexanderSpanier.TupleCochain

end OAI
