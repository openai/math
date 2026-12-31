module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Alternating word identity -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open Equiv

variable {A : Type*} {d : ℕ}

section
variable [Monoid A]

/-- Interlace two lists. -/
def weave (x y : Fin d → A) : A := (List.ofFn (fun i => x i * y i)).prod

theorem weave_zero (x y : Fin 0 → A) : weave x y = 1 := rfl

theorem weave_succ (x y : Fin (d+1) → A) :
    weave x y = x 0 * (y 0 * weave (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
  rw [weave, List.ofFn_succ, List.prod_cons, mul_assoc]; rfl

theorem commute_weave (c : A) (x y : Fin d → A)
    (hx : ∀ i, Commute c (x i)) (hy : ∀ i, Commute c (y i)) :
    Commute c (weave x y) := by
  induction d with
  | zero => exact Commute.one_right c
  | succ d ih =>
    rw [weave_succ]
    exact (hx _).mul_right ((hy _).mul_right
      (ih _ _ (fun _ => hx _) (fun _ => hy _)))

theorem weave_extend (x y z : Fin d → A)
    (hx : ∀ i j, Commute (z i) (x j)) (hy : ∀ i j, Commute (z i) (y j)) :
    weave x (fun i => y i * z i) = weave x y * (List.ofFn z).prod := by
  induction d with
  | zero => simp [weave_zero]
  | succ d ih =>
    erw [weave_succ, weave_succ x y, List.ofFn_succ, List.prod_cons,
      ih (x ∘ Fin.succ) (y ∘ Fin.succ) (z ∘ Fin.succ)
        (fun _ _ => hx _ _) (fun _ _ => hy _ _)]
    have h := commute_weave (z 0) (x ∘ Fin.succ) (y ∘ Fin.succ)
      (fun _ => hx _ _) (fun _ => hy _ _)
    simp only [mul_assoc, h.left_comm]
    rfl

end

variable [Ring A] [Algebra ℂ A]

def sign (σ : Perm (Fin d)) : ℂ := ↑(σ.sign : ℤ)

/-- Capelli alternation. -/
def capelli (x y : Fin d → A) : A :=
  ∑ σ : Perm (Fin d), sign σ • weave (x ∘ σ) y

theorem capelli_zero {x : Fin d → A} (hx : ¬ LinearIndependent ℂ x) (y : Fin d → A) :
    capelli x y = 0 := by
  let m := (MultilinearMap.mkPiAlgebraFin ℂ d A).compLinearMap
    (fun i => LinearMap.mulRight ℂ (y i))
  have h := (MultilinearMap.alternatization m).map_linearDependent x hx
  rw [MultilinearMap.alternatization_apply] at h
  refine Eq.trans (Finset.sum_congr rfl (fun σ _ => ?_)) h
  rw [sign, Int.cast_smul_eq_zsmul]
  rfl

theorem capelli_extend (x y z : Fin d → A)
    (hx : ∀ i j, Commute (z i) (x j)) (hy : ∀ i j, Commute (z i) (y j)) :
    capelli x (fun i => y i * z i) = capelli x y * (List.ofFn z).prod := by
  rw [capelli, capelli, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [weave_extend (x ∘ σ) y z (fun _ _ => hx _ _) hy, smul_mul_assoc]

end OAI.NumberTheory.Langlands.HilbRep.PI
