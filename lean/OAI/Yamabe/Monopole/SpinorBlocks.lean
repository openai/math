module
public import OAI.Yamabe.Monopole.SpinorSpace

namespace OAI

/-! # Projections to sums of weight spaces -/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Classical in
/-- Orthogonal projection onto selected weight lines. -/
def cut (s : Set Weight) : Spinor →L[ℝ] Spinor := by
  refine LinearMap.toContinuousLinearMap ⟨⟨fun v => mk (fun i => if i ∈ s then v i else 0), ?_⟩, ?_⟩
  · intro v w
    ext i : 1
    simp
    split <;> simp
  · intro c v
    ext i : 1
    simp

@[simp] theorem cut_apply (s : Set Weight) (v : Spinor) (i) [Decidable (i ∈ s)] :
    cut s v i = if i ∈ s then v i else 0 := by
  simp [cut]

@[simp] theorem cut_smul (s : Set Weight) (z : ℂ) (v : Spinor) :
    cut s (z • v) = z • cut s v := by
  classical ext i : 1; simp

theorem inner_cut (s : Set Weight) (v w : Spinor) :
    inner ℂ (cut s v) w = inner ℂ v (cut s w) := by
  classical
  rw [inner_eq, inner_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [h]

theorem cut_cut (s t : Set Weight) (v : Spinor) :
    cut s (cut t v) = cut (s ∩ t) v := by
  classical ext i : 1; simp [@ite_and]

theorem cut_compl (s : Set Weight) (v : Spinor) :
    cut sᶜ v = v - cut s v := by
  classical ext i : 1; by_cases h : i ∈ s <;> simp [h]

/-- Projection to the trilinear block. -/
def tri : Spinor →L[ℝ] Spinor := cut {i | i.isLeft}

/-- Projection to the charged block. -/
def charged : Spinor →L[ℝ] Spinor := cut {i | i.isRight}

/-- Projection to charge +1 under the `D`-circle. -/
def plus : Spinor →L[ℝ] Spinor := cut {i | i.elim (fun _ => False) (fun p => p.2.2 = 0)}

/-- Projection to charge −1 under the `D`-circle. -/
def minus : Spinor →L[ℝ] Spinor := cut {i | i.elim (fun _ => False) (fun p => p.2.2 = 1)}

@[simp] theorem tri_smul (z : ℂ) (v : Spinor) : tri (z • v) = z • tri v :=
  cut_smul ..

theorem inner_tri (v w : Spinor) : inner ℂ (tri v) w = inner ℂ v (tri w) :=
  inner_cut ..

@[simp] theorem tri_inl (v : Spinor) (i) : tri v (.inl i) = v (.inl i) := by
  classical simp [tri]

@[simp] theorem tri_inr (v : Spinor) (i) : tri v (.inr i) = 0 := by
  classical simp [tri]

@[simp] theorem charged_smul (z : ℂ) (v : Spinor) : charged (z • v) = z • charged v :=
  cut_smul ..

theorem inner_charged (v w : Spinor) : inner ℂ (charged v) w = inner ℂ v (charged w) :=
  inner_cut ..

@[simp] theorem charged_inl (v : Spinor) (i) : charged v (.inl i) = 0 := by
  classical simp [charged]

@[simp] theorem charged_inr (v : Spinor) (i) : charged v (.inr i) = v (.inr i) := by
  classical simp [charged]

@[simp] theorem plus_smul (z : ℂ) (v : Spinor) : plus (z • v) = z • plus v :=
  cut_smul ..

theorem inner_plus (v w : Spinor) : inner ℂ (plus v) w = inner ℂ v (plus w) :=
  inner_cut ..

@[simp] theorem plus_inl (v : Spinor) (i) : plus v (.inl i) = 0 := by
  classical simp [plus]

@[simp] theorem plus_inr (v : Spinor) (i) : plus v (.inr i) =
    if i.2.2 = 0 then v (.inr i) else 0 := by
  classical
  by_cases h : i.2.2 = 0 <;> simp [plus, h]

@[simp] theorem minus_smul (z : ℂ) (v : Spinor) : minus (z • v) = z • minus v :=
  cut_smul ..

theorem inner_minus (v w : Spinor) : inner ℂ (minus v) w = inner ℂ v (minus w) :=
  inner_cut ..

@[simp] theorem minus_inl (v : Spinor) (i) : minus v (.inl i) = 0 := by
  classical simp [minus]

@[simp] theorem minus_inr (v : Spinor) (i) : minus v (.inr i) =
    if i.2.2 = 1 then v (.inr i) else 0 := by
  classical
  by_cases h : i.2.2 = 1 <;> simp [minus, h]

private theorem cases_charge (x : Fin 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) x

local macro "split_coeff" : tactic => `(tactic|
  (ext i : 1
   rcases i with i | ⟨a,b,c⟩
   · simp
   · rcases cases_charge c with h|h <;> subst c <;> simp))

theorem tri_add_charged (v : Spinor) : tri v + charged v = v := by split_coeff

theorem plus_add_minus (v : Spinor) : plus v + minus v = charged v := by split_coeff

@[simp] theorem tri_tri (v : Spinor) : tri (tri v) = tri v := by split_coeff
@[simp] theorem tri_charged (v : Spinor) : tri (charged v) = 0 := by split_coeff
@[simp] theorem tri_plus (v : Spinor) : tri (plus v) = 0 := by split_coeff
@[simp] theorem tri_minus (v : Spinor) : tri (minus v) = 0 := by split_coeff
@[simp] theorem charged_tri (v : Spinor) : charged (tri v) = 0 := by split_coeff
@[simp] theorem charged_charged (v : Spinor) : charged (charged v) = charged v := by split_coeff
@[simp] theorem charged_plus (v : Spinor) : charged (plus v) = plus v := by split_coeff
@[simp] theorem charged_minus (v : Spinor) : charged (minus v) = minus v := by split_coeff
@[simp] theorem plus_tri (v : Spinor) : plus (tri v) = 0 := by split_coeff
@[simp] theorem plus_charged (v : Spinor) : plus (charged v) = plus v := by split_coeff
@[simp] theorem plus_plus (v : Spinor) : plus (plus v) = plus v := by split_coeff
@[simp] theorem plus_minus (v : Spinor) : plus (minus v) = 0 := by split_coeff
@[simp] theorem minus_tri (v : Spinor) : minus (tri v) = 0 := by split_coeff
@[simp] theorem minus_charged (v : Spinor) : minus (charged v) = minus v := by split_coeff
@[simp] theorem minus_plus (v : Spinor) : minus (plus v) = 0 := by split_coeff
@[simp] theorem minus_minus (v : Spinor) : minus (minus v) = minus v := by split_coeff

end Yamabe.Monopole.Spinor

end

end OAI
