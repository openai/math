module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Tally
public import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
Convex combinations with three weights, for activation networks.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally

/-- Index of the inputs to an averaging step. -/
inductive Pin | a | b | c
deriving DecidableEq, Inhabited

instance : Law Pin (internalSpace Dyn.{0}) := Law.pull std
instance : AllLegal Pin := ⟨fun p => legal_all (std p)⟩

def Pin.hyp (p : Pin) : Hy Pin := std p

@[legal] theorem legal_std_pin : Legal Pin.hyp := legal_fun fun _ _ h => h

@[legal] theorem legal_eq_pin : Legal (fun p q : Pin => p = q) := by
  have : Legal (fun p q : Pin => p.hyp = q.hyp) := by legal
  simpa only [Pin.hyp,std_inj] using this

variable {α : Type*} {S : Space} [Law α S]

def triple (x y z : α) : Pin → α
  | .a => x
  | .b => y
  | .c => z

attribute [simp] triple

@[legal] theorem legal_triple : Legal (triple (α := α)) := by
  rw [show triple (α:=α) = fun x y z p => if p = .a then x else if p = .b then y else z from by
    funext x y z p; cases p <;> rfl]
  legal

instance [AllLegal α] : AllLegal (Pin → α) := by
  constructor; intro f
  rw [show f = triple (f .a) (f .b) (f .c) from funext (fun p => by cases p <;> rfl)]
  legal

/-- Standard data type (type checked with constraints). -/
structure Distribution where
  a : ℝ
  b : ℝ
  c : ℝ
  spec : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1

def Distribution.avg (w : Distribution) (x y z : ℝ) := w.a*x + w.b*y + w.c*z

abbrev Weights := Hy Distribution

namespace Weights

@[internal] def a (w : Weights) : ℝˢ := ★(w.a)
@[internal] def b (w : Weights) : ℝˢ := ★(w.b)
@[internal] def c (w : Weights) : ℝˢ := ★(w.c)

@[internal] def make (a b c : ℝˢ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1) : Weights :=
  ★(⟨a,b,c,h⟩)

@[simp] theorem a_make (x y z : ℝˢ) (h) : (make x y z h).a = x := by standardize with h; rfl
@[simp] theorem b_make (x y z : ℝˢ) (h) : (make x y z h).b = y := by standardize with h; rfl
@[simp] theorem c_make (x y z : ℝˢ) (h) : (make x y z h).c = z := by standardize with h; rfl

variable (w : Weights) {g : Scale}

@[trop_trigger a, trop_trigger b, trop_trigger c] theorem spec :
    0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ w.a + w.b + w.c = 1 := by
  standardize; exact w.spec

@[internal] def avg3 (x y z : ℝˢ) := w.a*x + w.b*y + w.c*z

/-- Mean in the internal reals. -/
def avg (f : Pin → ℝˢ) := w.avg3 (f .a) (f .b) (f .c)

@[legal] theorem legal_avg : Legal avg := by unfold avg; legal

/-- Mean in the residue. -/
def E (f : Pin → g.R) :=
  (g.res w.a)*f .a + (g.res w.b)*f .b + (g.res w.c)*f .c

@[legal] theorem legal_E : Legal (E (g:=g)) := by
  change Legal (fun (w : Weights) (f : Pin → g.R) =>
    g.res' w.a (by trop) * f .a + g.res' w.b (by trop) * f .b + g.res' w.c (by trop) * f .c)
  legal

theorem res_spec (g : Scale) :
    0 ≤ g.res w.a ∧ 0 ≤ g.res w.b ∧ 0 ≤ g.res w.c ∧
    g.res w.a + g.res w.b + g.res w.c = 1 := by rtrop

theorem avg_const (x : ℝˢ) : w.avg (fun _ => x) = x := by
  cash [w.spec] unfold [avg, avg3]

theorem E_const (x : g.R) : w.E (fun _ => x) = x := by
  cash [w.res_spec g] unfold [E]

instance : Summator w.avg where
  Valid _ := True
  valid_const _ := trivial
  valid_add _ _ := trivial
  valid_mul _ {_} _ := trivial
  mass := 1
  map_const _ := by rw [avg_const, one_mul]
  map_add _ _ := by cash unfold [avg, avg3]
  map_mul _ {_} _ := by cash unfold [avg, avg3]

instance : Ascend w.avg (· ≤ ·) where
  lift _ {_ _} _ _ h := by cash [w.spec, h .a, h .b, h .c] unfold [avg, avg3]

instance : Ascend w.avg (· < ·) where
  lift _ {_ _} _ _ h := by cash [w.spec, h .a, h .b, h .c] unfold [avg, avg3]

instance : Summator (w.E (g:=g)) where
  Valid _ := True
  valid_const _ := trivial
  valid_add _ _ := trivial
  valid_mul _ {_} _ := trivial
  mass := 1
  map_const _ := by rw [E_const, one_mul]
  map_add _ _ := by cash unfold [E]
  map_mul _ {_} _ := by cash unfold [E]

instance : Ascend (w.E (g:=g)) (· ≤ ·) where
  lift _ {_ _} _ _ h := by cash [w.res_spec g, h .a, h .b, h .c] unfold [E]

instance : Ascend (w.E (g:=g)) (· < ·) where
  lift _ {_ _} _ _ h := by cash [w.res_spec g, h .a, h .b, h .c] unfold [E]

instance (k : ℝˢ) : Ascend w.avg (AlmostLE k) where
  lift _ {_ _} _ _ h :=
    .add (.add ((h .a).mul_left_nonneg (by trop) (by trop))
      ((h .b).mul_left_nonneg (by trop) (by trop))) ((h .c).mul_left_nonneg (by trop) (by trop))

instance (k : ℝˢ) : Ascend w.avg (AlmostEq k) where
  lift _ {_ _} _ _ h :=
    .add (.add ((h .a).mul_left (by trop)) ((h .b).mul_left (by trop)))
      ((h .c).mul_left (by trop))

theorem E_approx (f : Pin → g.R) :
    (w.E f).val =ₐ[g.v] w.avg (fun p => (f p).val) := by
  unfold E avg avg3
  push_cast
  apply AlmostEq.add
  · apply AlmostEq.add
    · exact AlmostEq.mul_right (by rtrop) (by rtrop)
    · exact AlmostEq.mul_right (by rtrop) (by rtrop)
  · exact AlmostEq.mul_right (by rtrop) (by rtrop)

theorem res_avg {f : Pin → ℝˢ} (m : ∀ p, g.Mod (f p)) :
    g.res (w.avg f) = w.E (fun p => g.res (f p)) := by
  apply Scale.res_eq
  apply AlmostEq.trans _ (E_approx w _).symm
  focus_sum
  exact fun p => Scale.res_approx (m p)

/-- Two-point distribution (zero on c); weight t on b. -/
@[internal] def two (t : ℝˢ) (ht : 0 ≤ t ∧ t ≤ 1) : Weights :=
  make (1-t) t 0 (by trop)

theorem E_two (t : ℝˢ) (ht) (f : Pin → g.R) :
    (two t ht).E f = (1-g.res t)*f .a + g.res t * f .b := by
  simp [E,two,Scale.res_sub g.mod_one (show g.Mod t from by trop)]

theorem avg_two (t : ℝˢ) (ht) (f : Pin → ℝˢ) :
    (two t ht).avg f = (1-t)*f .a + t * f .b := by
  simp [avg,avg3,two]

@[internal] def unary := two 0 (by trop)

theorem E_unary (f : Pin → g.R) : unary.E f = f .a := by simp [unary,E_two]
theorem avg_unary (f : Pin → ℝˢ) : unary.avg f = f .a := by simp [unary,avg_two]

end Weights
end OAI.NumberTheory.RankCircuits.Dynamo
