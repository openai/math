module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Range skeleton of a simple walk

Variant proof engine for P4.
We keep only times when the walk extends its running interval; this allows
entirely finite-horizon arguments with no tail or stopping estimates. We only
need the resulting two-point transitions, not the simple walk itself.

At depth `d`, position is at one endpoint of the visited interval of width
`d = a + b`; distances to left/right are `a`/`b`. Next, go to one of the
points immediately outside the interval (increments `-(a+1)` or `b+1`),
with weights chosen so the position is a martingale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

inductive Node
  | root
  | left (w : Node)
  | right (w : Node)
deriving DecidableEq

namespace Node

def depth : Node → ℕ
  | root => 0
  | left w | right w => w.depth + 1

def a : Node → ℕ
  | root | left _ => 0
  | right w => w.depth + 1

def b : Node → ℕ
  | root | right _ => 0
  | left w => w.depth + 1

def pos : Node → ℤ
  | root => 0
  | left w => w.pos - (w.a + 1)
  | right w => w.pos + (w.b + 1)

variable (w : Node)

@[simp] lemma root_depth : root.depth = 0 := by
  rw [depth]

@[simp] lemma left_depth : w.left.depth = w.depth + 1 := by
  rw [depth]

@[simp] lemma right_depth : w.right.depth = w.depth + 1 := by
  rw [depth]

@[simp] lemma root_a : root.a = 0 := by
  rw [a]

@[simp] lemma left_a : w.left.a = 0 := by
  rw [a]

@[simp] lemma right_a : w.right.a = w.depth + 1 := by
  rw [a]

@[simp] lemma root_b : root.b = 0 := by
  rw [b]

@[simp] lemma left_b : w.left.b = w.depth + 1 := by
  rw [b]

@[simp] lemma right_b : w.right.b = 0 := by
  rw [b]

@[simp] lemma root_pos : root.pos = 0 := by
  rw [pos]

@[simp] lemma left_pos : w.left.pos = w.pos - (w.a + 1) := by
  rw [pos]

@[simp] lemma right_pos : w.right.pos = w.pos + (w.b + 1) := by
  rw [pos]

lemma add : w.a + w.b = w.depth := by cases w <;> simp

lemma edge : w.a = 0 ∨ w.b = 0 := by cases w <;> simp

lemma add' : (w.a : ℝ) + w.b = w.depth := by exact_mod_cast w.add

lemma mul' : (w.a + 1 : ℝ) * (w.b + 1 : ℝ) = w.depth + 1 := by
  cases w <;> simp

/-- Extent to right of origin. -/
def nr : ℤ := w.pos + w.b

/-- Extent to left of origin. -/
def nl : ℤ := w.a - w.pos

@[simp] lemma root_nr : root.nr = 0 := rfl
@[simp] lemma root_nl : root.nl = 0 := rfl

lemma nl_add_nr : w.nl + w.nr = w.depth := by
  unfold nl nr
  have := w.add
  omega

@[simp] lemma left_nr : w.left.nr = w.nr := by
  have := w.add
  simp [nr]; omega

@[simp] lemma right_nr : w.right.nr = w.nr + 1 := by simp [nr, add_assoc]

@[simp] lemma left_nl : w.left.nl = w.nl + 1 := by simp [nl]; omega

@[simp] lemma right_nl : w.right.nl = w.nl := by
  have := w.add
  simp [nl]; omega

lemma nl_nonneg : 0 ≤ w.nl := by
  induction w <;> simp <;> omega

lemma nr_nonneg : 0 ≤ w.nr := by
  induction w <;> simp <;> omega

def probL : ℝ := (w.b + 1) / (w.depth + 2 : ℝ)
def probR : ℝ := (w.a + 1) / (w.depth + 2 : ℝ)

lemma prob_add : w.probL + w.probR = 1 := by
  unfold probL probR
  field_simp
  linarith [w.add']

lemma probL_pos : 0 < w.probL := by unfold probL; positivity
lemma probR_pos : 0 < w.probR := by unfold probR; positivity


lemma jump : w.probL * (w.a + 1) = w.probR * (w.b + 1) := by
  unfold probL probR
  ring

lemma jump_le : w.probL * (w.a + 1) ≤ 1 := by
  unfold probL
  field_simp
  linarith [w.mul']

lemma jump_sq :
    w.probL * (w.a + 1 : ℝ)^2 + w.probR * (w.b + 1 : ℝ)^2 = w.depth + 1 := by
  calc
    _ = w.probL * (w.a + 1) * (w.a + 1) + w.probR * (w.b + 1) * (w.b + 1) := by ring
    _ = w.probR * (w.b + 1) * (w.a + 1) + w.probL * (w.a + 1) * (w.b + 1) := by rw [w.jump]
    _ = (w.probL + w.probR) * ((w.a + 1) * (w.b + 1)) := by ring
    _ = _ := by rw [w.prob_add, one_mul, w.mul']

end Node
open Node

variable {f g v : Node → ℝ} {w : Node}

/-- Conditional mean over children. -/
def step (f : Node → ℝ) (w : Node) : ℝ :=
  w.probL * f w.left + w.probR * f w.right

lemma step_le {x y : ℝ} (hl : f w.left ≤ x) (hr : f w.right ≤ y) :
    step f w ≤ w.probL * x + w.probR * y :=
  add_le_add (mul_le_mul_of_nonneg_left hl w.probL_pos.le)
    (mul_le_mul_of_nonneg_left hr w.probR_pos.le)

@[simp] lemma step_const (x : ℝ) (w : Node) : step (fun _ => x) w = x := by
  simp only [step]
  rw [← add_mul, w.prob_add, one_mul]

lemma step_add (f g : Node → ℝ) (w : Node) :
    step (fun u => f u + g u) w = step f w + step g w := by simp only [step]; ring

lemma step_sub (f g : Node → ℝ) (w : Node) :
    step (fun u => f u - g u) w = step f w - step g w := by simp only [step]; ring

def Harmonic (f : Node → ℝ) : Prop := ∀ w, step f w = f w

/-- Two-point harmonic process `f` with explicit velocity `v`. -/
structure Moves (f v : Node → ℝ) : Prop where
  left (w : Node) : f w.left = f w - (w.a + 1) * v w
  right (w : Node) : f w.right = f w + (w.b + 1) * v w

namespace Moves

variable {u : Node → ℝ}

lemma harmonic (hf : Moves f v) : Harmonic f := by
  intro w
  simp only [step]
  rw [hf.left, hf.right]
  linear_combination (f w) * w.prob_add - (v w) * w.jump

lemma smul (hf : Moves f v) (c : ℝ) :
    Moves (fun w => c * f w) (fun w => c * v w) where
  left w := by rw [hf.left]; ring
  right w := by rw [hf.right]; ring

lemma div_const (hf : Moves f v) (c : ℝ) :
    Moves (fun w => f w / c) (fun w => v w / c) where
  left w := by rw [hf.left]; ring
  right w := by rw [hf.right]; ring

lemma sub_const (hf : Moves f v) (c : ℝ) :
    Moves (fun w => f w - c) v where
  left w := by rw [hf.left]; ring
  right w := by rw [hf.right]; ring

lemma sub (hf : Moves f v) (hg : Moves g u) :
    Moves (fun w => f w - g w) (fun w => v w - u w) where
  left w := by rw [hf.left, hg.left]; ring
  right w := by rw [hf.right, hg.right]; ring

lemma step_mul (hf : Moves f v) (hg : Moves g u) (w : Node) :
    step (fun z => f z * g z) w = f w * g w + (w.depth + 1) * v w * u w := by
  simp only [step]
  rw [hf.left, hf.right, hg.left, hg.right]
  linear_combination
    (f w) * (g w) * w.prob_add + (v w) * (u w) * w.jump_sq -
      (f w * u w + g w * v w) * w.jump

lemma step_sq (hf : Moves f v) (w : Node) :
    step (fun z => (f z)^2) w = (f w)^2 + (w.depth + 1) * (v w)^2 := by
  simp only [sq, hf.step_mul hf, mul_assoc]

end Moves

def integralV (v : Node → ℝ) : Node → ℝ
  | root => 0
  | left w => integralV v w - (w.a + 1) * v w
  | right w => integralV v w + (w.b + 1) * v w

@[simp] lemma integralV_root (v : Node → ℝ) : integralV v root = 0 := rfl
lemma integralV_moves (v : Node → ℝ) : Moves (integralV v) v := ⟨fun _ => rfl, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
