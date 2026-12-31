module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Split

/-! # Rectangular additivity -/

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped Classical

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {S X Y A Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {D : Duty S A Λ}

/-- Difference of pressures from zero (larger fee ⇒ larger cost). -/
def cost (D : Duty S A Λ) (f : S → ℝ) : ℝ := rk (D.pay 0) - rk (D.pay f)

structure Pair (D : Duty S A Λ) (x : S → X) (y : S → Y) : Prop extends D.Law where
  wood : D.Wood x
  cartesian : ∀ {f : X → ℝ} {g : Y → ℝ}, Flat f → Flat g →
    D.cost (fun s ↦ f (x s) + g (y s)) = D.cost (f ∘ x) + D.cost (g ∘ y)

variable {κ : Type*}
variable {x : S → X} {y : S → Y} (pair : D.Pair x y) {f : X → ℝ} {V : Y → ℝ}
  {z : Y → κ}

include pair

lemma Pair.plus (hf : Flat f) (hV : Flat V)
    (hs : D.Splits 0 (V ∘ y) (z ∘ y)) :
    D.Splits (f ∘ x) (fun s ↦ f (x s) + V (y s)) (z ∘ y) := by
  intro i
  have full := pair.cartesian hf hV
  have step (T : Set κ) :
      rk (D.pay (toggle (f ∘ x) (fun s ↦ f (x s) + V (y s)) (z ∘ y) T)) =
        rk (D.pay (f ∘ x)) - D.cost (toggle 0 (V ∘ y) (z ∘ y) T) := by
    have h := pair.cartesian hf (flat_toggle (.const 0) hV z T)
    rw [show (fun s ↦ f (x s) + toggle (fun _ ↦ 0) V z T (y s)) =
      toggle (f ∘ x) (fun s ↦ f (x s) + V (y s)) (z ∘ y) T by
        funext; simp [toggle]; split <;> simp] at h
    unfold cost at *
    rw [show toggle (fun _ ↦ 0) V z T ∘ y = toggle 0 (V ∘ y) (z ∘ y) T from rfl] at h
    linear_combination -h
  rw [step, step]
  unfold cost at *
  linarith [hs i]

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
