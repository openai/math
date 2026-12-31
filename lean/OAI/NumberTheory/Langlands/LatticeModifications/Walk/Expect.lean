module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Node
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Expectation and energy of processes on the range skeleton -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Node Finset

/-- Expectation over all nodes of depth n. -/
def ave : ℕ → (Node → ℝ) → ℝ
  | 0, f => f root
  | n+1, f => ave n (step f)

variable (n : ℕ) (f g : Node → ℝ)

@[simp] lemma ave_zero : ave 0 f = f root := rfl
lemma ave_succ : ave (n+1) f = ave n (step f) := rfl

lemma ave_mono {f g : Node → ℝ} (h : ∀ w, w.depth = n → f w ≤ g w) :
    ave n f ≤ ave n g := by
  induction n generalizing f g with
  | zero => exact h root rfl
  | succ n ih =>
    rw [ave_succ, ave_succ]
    exact ih fun w hw => step_le (h _ (by simp [hw])) (h _ (by simp [hw]))

lemma ave_congr {f g : Node → ℝ} (h : ∀ w, w.depth = n → f w = g w) :
    ave n f = ave n g :=
  le_antisymm (ave_mono n fun w hw => (h w hw).le) (ave_mono n fun w hw => (h w hw).ge)

@[simp] lemma ave_const (c : ℝ) : ave n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ave_succ]
    exact (ave_congr _ fun w _ => step_const c w).trans ih

lemma ave_le {f : Node → ℝ} {c : ℝ} (h : ∀ w, w.depth = n → f w ≤ c) :
    ave n f ≤ c :=
  (ave_mono n h).trans (ave_const _ _).le

lemma le_ave {f : Node → ℝ} {c : ℝ} (h : ∀ w, w.depth = n → c ≤ f w) :
    c ≤ ave n f :=
  (ave_const _ _).ge.trans (ave_mono n h)

lemma ave_add : ave n (fun w => f w + g w) = ave n f + ave n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [ave_succ, ave_succ, ave_succ, ← ih]
    exact ave_congr _ fun _ _ => step_add ..

lemma ave_sub : ave n (fun w => f w - g w) = ave n f - ave n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [ave_succ, ave_succ, ave_succ, ← ih]
    exact ave_congr _ fun _ _ => step_sub ..

lemma ave_mul (c : ℝ) : ave n (fun w => c * f w) = c * ave n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [ave_succ, ave_succ, ← ih]
    exact ave_congr _ fun _ _ => by unfold step; ring

lemma ave_div (c : ℝ) : ave n (fun w => f w / c) = ave n f / c := by
  simp only [div_eq_inv_mul, ave_mul]

lemma ave_sum {ι : Type*} (s : Finset ι) (f : ι → Node → ℝ) :
    ave n (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, ave n (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [ave_add]

lemma ave_telescope :
    ∑ k ∈ range n, ave k (fun w => step f w - f w) = ave n f - f root := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, ave_sub, ave_succ]
    ring

lemma Harmonic.ave_eq {f : Node → ℝ} (hf : Harmonic f) :
    ave n f = f root := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ave_succ, show step f = f from funext hf, ih]

/-- Natural energy through depth `n` of a velocity process. -/
def energy (n : ℕ) (v : Node → ℝ) : ℝ :=
  ∑ k ∈ range n, (k+1 : ℝ) * ave k fun w => (v w)^2

lemma energy_nonneg (v : Node → ℝ) : 0 ≤ energy n v :=
  sum_nonneg fun k _ => mul_nonneg (by positivity) (le_ave _ fun _ _ => sq_nonneg _)

lemma energy_div (v : Node → ℝ) (c : ℝ) :
    energy n (fun w => v w / c) = energy n v / c^2 := by
  unfold energy
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, ih]
    rw [add_div]
    simp only [div_pow, ave_div, mul_div_assoc]

lemma Moves.energy_eq {f v : Node → ℝ} (hf : Moves f v) :
    energy n v = ave n (fun w => (f w)^2) - (f root)^2 := by
  refine Eq.trans ?_ (ave_telescope n _)
  refine sum_congr rfl fun k _ => ?_
  rw [← ave_mul]
  exact ave_congr _ fun w hw => by rw [hf.step_sq, hw]; ring

lemma Moves.increments {f v : Node → ℝ} (hf : Moves f v) :
    ave n (fun w => (f w - f root)^2) = energy n v := by
  rw [(hf.sub_const (f root)).energy_eq n]
  simp

lemma integralV_energy (v : Node → ℝ) :
    ave n (fun w => (integralV v w)^2) = energy n v := by
  rw [(integralV_moves v).energy_eq]
  simp

/-- Terminal first-moment comparison via a third martingale. -/
lemma Harmonic.ave_abs_sub_le {f g z : Node → ℝ} {c : ℝ}
    (hf : Harmonic f) (hg : Harmonic g) (hz : Harmonic z)
    (hfz : ∀ w, z w - c ≤ f w) (hgz : ∀ w, z w - c ≤ g w)
    (hf0 : f root ≤ z root + c) (hg0 : g root ≤ z root + c) :
    ave n (fun w => |f w - g w|) ≤ 4 * c := by
  calc
    _ ≤ ave n (fun w => f w + g w - 2 * z w + 2 * c) := by
      refine ave_mono _ fun w _ => abs_le.mpr ?_
      constructor <;> linarith [hfz w, hgz w]
    _ ≤ 4*c := by
      rw [ave_add, ave_sub, ave_add, ave_mul, ave_const,
        hf.ave_eq, hg.ave_eq, hz.ave_eq]
      linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
