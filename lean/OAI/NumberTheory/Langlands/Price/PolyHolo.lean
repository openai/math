module

public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
public import OAI.NumberTheory.Langlands.Price.PolyDef
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial prices are holomorphic
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Price

open Filter

variable {C : TriCat.{0}} {P : ℂ → Price C} {s : Set ℂ} {F : C → Polynomial ℂ} {D : ℕ}

lemma PolyOn.holoOn (h : PolyOn P s F D) : HoloOn P s where
  continuousOn := h.continuousOn
  differentiableOn X :=
    (F X).differentiable.differentiableOn.congr (fun _ hz => (h.eval hz X).symm)
  finite z _ := by
    classical
    let r := Finset.range (D+1)
    let c (n : ℕ) (X : C) := (F X).coeff n
    refine ⟨Submodule.span ℂ (r.image c : Finset _), ⟨_, rfl⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have e : (P w).Z = ∑ n ∈ r, w ^ n • c n := by
      funext X
      rw [← h.eval hw, Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_iff.mpr (h.deg X)), Finset.sum_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [e]
    exact Submodule.sum_mem _ (fun _ hn => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem c hn)))

lemma IsPolyOn.holoOn (h : IsPolyOn P s D) : HoloOn P s := by
  obtain ⟨_, p⟩ := h
  exact p.holoOn

end OAI.NumberTheory.Langlands.Price
