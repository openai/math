module

public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.NumberTheory.Langlands.Tensor.Law
public import OAI.NumberTheory.Langlands.Tensor.Format.Local
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Uniform homogeneous-sector gain

The finite-size estimate for spreading penalties, serving P1
`measurements:P:pen` as well as P7's nonarchimedean gain calculation.
Uniform expectation over weak compositions, for arbitrary simultaneous
scores on input legs of a polynomial multiplication tensor.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty

open scoped BigOperators
open Finset

variable {I X W K : Type} [Fintype I] [Fintype W] [Field K]

/-- Monomials in variables `W` of homogeneous degree `d`. -/
@[ext] structure Mon (W : Type) [Fintype W] (d : ℕ) where
  val : W → ℕ
  property : ∑ j, val j = d

variable {n : ℕ} {d : I → ℕ}

theorem Mon.le_degree (a : Mon W n) (j : W) : a.val j ≤ n :=
  (single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq a.property

instance : Fintype (Mon W n) := by
  classical
  exact Fintype.ofInjective (β := W → Fin (n+1))
    (fun a j => ⟨a.val j, Nat.lt_succ_of_le (a.le_degree j)⟩)
    fun _ _ e => Mon.ext (funext fun j => congrArg Fin.val (congrFun e j))

instance [Nonempty W] : Nonempty (Mon W n) := by
  classical
  exact ⟨⟨fun i => if i = Classical.arbitrary W then n else 0, by simp⟩⟩

/-- Input indices as a tuple. -/
abbrev Args (W : Type) [Fintype W] (d : I → ℕ) := ∀ i, Mon W (d i)

/-- Coordinates in the sector. -/
abbrev Index (W : Type) [Fintype W] (d : I → ℕ) :=
  Mon W (∑ i, d i) × Args W d

/-- Format: output site `x`; input sites `y i`. -/
def fmt (x : X) (y : I → X) : Format X (Index W d) :=
  (Format.single x).prod (Format.pi fun i => Format.single (y i))

open Classical in
/-- Homogeneous multiplication tensor. -/
def mulK (z : Index W d) : K :=
  if z.1.val = ∑ i, (z.2 i).val then 1 else 0

abbrev Scores (W : Type) [Fintype W] (d : I → ℕ) := ∀ i, Mon W (d i) → ℝ

def total (g : Scores W d) (z : Index W d) : ℝ :=
  ∑ i, g i (z.2 i)

lemma total_local (g : Scores W d) (x : X) (y : I → X) :
    (fmt x y).LocalSum (total g) := by
  apply Format.LocalSum.sum
  intro i _
  exact .site (y i) fun _ _ e => congrArg (g i) (by simpa using e.2 i)

/-- Binomial fees paid by a bounded potential. -/
def Loss (τ : Tariff K) (C : ℝ) : Prop :=
  τ.side = 0 ∧ 0 ≤ C ∧ ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
    (∀ n, D n ≤ C * Real.sqrt n) ∧
    ∀ n k : ℕ, k ≤ n →
      ↑(D n - D k - D (n-k)) ≤ τ.charge (n.choose k)

lemma loss_trivial [CharZero K] : Loss (Tariff.trivial (K := K)) 0 := by
  refine ⟨rfl, le_rfl, fun _ => 0, fun _ => le_rfl, by simp, fun n k h => ?_⟩
  rw [Tariff.charge_trivial (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')]
  simp

class API : Prop where
  penalty : ∀ {I X W K : Type} [Fintype I] [Fintype W] [Nonempty W] [Field K]
    {d : I → ℕ} {p : Price X K} {τ : Tariff K} {C},
    p.Law τ → Loss τ C → ∀ (x : X) (y : I → X) (g : Scores W d),
    p.eval (fmt (W := W) (d := d) x y) mulK + ↑(∑ i, 𝔼 a, g i a) ≤
      p.score (fmt x y) mulK (total g) + ↑(∑ i, C * Real.sqrt (Fintype.card W * (d i : ℝ)))

end OAI.NumberTheory.Langlands.Tensor.Penalty
