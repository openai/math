module

public import OAI.NumberTheory.Langlands.Law.Basic
public import OAI.NumberTheory.Langlands.FlagSeparation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.PiLex

/-!
# Binary tree and ladder bounds (interfaces)

Reduction of the qualitative no-ladders principle to the quantitative
binary-tree theorem. The constants and bounds here are uniform in the
category for fixed seed constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

/-- Columns distinguish left and right (column thresholds can vary). -/
def IsLadder {n : ℕ} (δ : ℝ) (a : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → a i j + δ ≤ a k j

/-- Witnesses to a binary decision tree. `u` specifies the path up to level `i`. -/
def IsTree {X Y : Type*} {d : ℕ} (δ : ℝ) (f : X → Y → ℝ) (x : (Fin d → Bool) → X) : Prop :=
  ∀ (i : Fin d) (u : Fin d → Bool), ∃ y,
    ∀ l r : Fin d → Bool,
      (∀ j < i, l j = u j) → (∀ j < i, r j = u j) →
      l i = false → r i = true →
      f (x l) y + δ ≤ f (x r) y

theorem IsLadder.tree {X Y : Type*} (d : ℕ) {δ : ℝ} {f : X → Y → ℝ}
    {x : Fin (3^d) → X} {y : Fin (3^d) → Y}
    (h : IsLadder δ fun i j => f (x i) (y j)) :
    ∃ z : (Fin d → Bool) → X, IsTree δ f z := by
  let D := Fin d → Fin 3
  let : Fintype (Lex D) := show Fintype D from inferInstance
  let e : Lex D ≃o Fin (3^d) :=
    (Fintype.orderIsoFinOfCardEq _ (by change Fintype.card D = _; simp [D])).symm
  let w (u : Fin d → Bool) : D := fun i => cond (u i) 2 0
  refine ⟨(fun u => x (e (w u))), ?_⟩
  intro i u
  let v : D := fun j => if j < i then w u j else 1
  refine ⟨y (e v), ?_⟩
  intro l r hl hr hli hri
  apply h <;> apply e.strictMono <;> refine ⟨i, ?_, ?_⟩
  · intro j hj
    simp [w, v, hj, hl j hj]
  · simp [w, v, hli]
  · intro j hj
    simp [w, v, hj, hr j hj]
  · simp [w, v, hri]

variable (A : Ac.{0}) [Abel A] [Measured A] (ι : Type)

structure Probe where
  obj : A
  pos : 0 < len A obj
  arr : ι → Mor obj obj

variable {A ι}

def Probe.fmt (x : Probe A ι) : Fmt A ι := ⟨x.obj, x.obj, x.arr⟩

variable [Tensor A] [Fintype ι]

/-- Rank of a paired format. -/
def Fmt.value (p q : Fmt A ι) : ℝ := (len A).rk (Fmt.pair (tensorBi A) p q)

/-- Normalized test value. -/
def Probe.value (x y : Probe A ι) : ℝ :=
  Fmt.value x.fmt y.fmt / (len A x.obj * len A y.obj)

open Real

def treeBound (δ : ℝ) : ℝ := (δ ^ 2)⁻¹ * log (2 / δ) * log (log (4 / δ))

/-- The binary tree estimate (`neutral:tree`). -/
class TreeAPI : Prop where
  bound (B : ℕ) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, ∀ {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
      [QLinear A] [AllLengths A],
      SeedAt A B →
      ∀ {d : ℕ} {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ {x : (Fin d → Bool) → Probe A ι},
          IsTree δ Probe.value x → log (2 + d) ≤ C * treeBound δ

class LadderAPI : Prop where
  bound (B : ℕ) (ι : Type) [Fintype ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
      [QLinear A] [AllLengths A],
      SeedAt A B →
      ∀ x y : Fin n → Probe A ι,
        ¬ IsLadder δ (fun i j => Probe.value (x i) (y j))

theorem ladder_of_tree [TreeAPI] : LadderAPI where
  bound B ι _ δ hδ := by
    obtain ⟨C,hC⟩ := TreeAPI.bound B ι
    obtain ⟨d,hd⟩ := exists_nat_gt (exp (C * treeBound (min δ 1)))
    refine ⟨3^d, ?_⟩
    intro A _ _ _ _ _ _ seed x y h
    have h' : IsLadder (min δ 1) (fun i j => (x i).value (y j)) :=
      fun i j k a b =>
        (add_le_add le_rfl (min_le_left _ _)).trans (h i j k a b)
    obtain ⟨z,hz⟩ := IsLadder.tree d (f := Probe.value) h'
    exact (lt_log_iff_exp_lt (by positivity)).mpr
      (hd.trans (lt_add_of_pos_left _ (by norm_num : (0:ℝ) < 2))) |>.not_ge
      (hC seed (lt_min hδ zero_lt_one) (min_le_right _ _) hz)

end OAI.NumberTheory.Langlands.Law

