module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Subobject distance for arbitrary length

This file does not assume faithfulness. For canonical faithful length
(`Measured`), see `LengthRanked`, which fits the general `Ranked` framework
and supplies the metric instance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Length

variable (ℓ : Length C ℝ) (A B D : Sb X)

theorem sbDist_eq : ℓ.sbDist A B = ℓ.sb A + ℓ.sb B - 2 * ℓ.sb (A ⊓ B) := by
  rw [sbDist, ← ℓ.modular]
  linarith

@[simp] theorem sbDist_self : ℓ.sbDist A A = 0 := by simp [sbDist]

theorem sbDist_comm : ℓ.sbDist A B = ℓ.sbDist B A := by rw [sbDist, sbDist, sup_comm, inf_comm]

theorem sbDist_of_le {A B : Sb X} (h : A ≤ B) : ℓ.sbDist A B = ℓ.sb B - ℓ.sb A := by
  rw [sbDist, sup_eq_right.mpr h, inf_eq_left.mpr h]

theorem sbDist_nonneg : 0 ≤ ℓ.sbDist A B :=
  sub_nonneg.mpr (ℓ.sb_mono (inf_le_left.trans le_sup_left))

theorem sbDist_triangle : ℓ.sbDist A D ≤ ℓ.sbDist A B + ℓ.sbDist B D := by
  simp only [sbDist_eq]
  have h₁ : A ⊓ B ⊔ B ⊓ D ≤ B := sup_le inf_le_right inf_le_left
  have h₂ : A ⊓ B ⊓ (B ⊓ D) ≤ A ⊓ D := inf_le_inf inf_le_left inf_le_right
  linarith [ℓ.modular (A ⊓ B) (B ⊓ D), ℓ.sb_mono h₁, ℓ.sb_mono h₂]

theorem sbDist_add_inf :
    ℓ.sbDist A B = ℓ.sbDist A (A ⊓ B) + ℓ.sbDist (A ⊓ B) B := by
  rw [ℓ.sbDist_comm A (A ⊓ B), ℓ.sbDist_of_le inf_le_left,
    ℓ.sbDist_of_le inf_le_right, sbDist_eq, two_mul, add_sub_add_comm]

theorem sub_le_sbDist : ℓ.sb A - ℓ.sb B ≤ ℓ.sbDist A B :=
  sub_le_sub (ℓ.sb_mono le_sup_left) (ℓ.sb_mono inf_le_right)

/-- Criterion for monotone propagation to nonexpanding maps. -/
theorem sbDist_nonexp {f : Sb X → Sb Y} (hm : Monotone f)
    (h : ∀ ⦃A B⦄, A ≤ B → ℓ.sb (f B) - ℓ.sb (f A) ≤ ℓ.sb B - ℓ.sb A)
    (A B) : ℓ.sbDist (f A) (f B) ≤ ℓ.sbDist A B := by
  -- Or compare via the image of their meet and triangle
  refine le_trans ?_ (h (show A ⊓ B ≤ A ⊔ B from inf_le_left.trans le_sup_left))
  exact sub_le_sub (ℓ.sb_mono (sup_le (hm le_sup_left) (hm le_sup_right)))
    (ℓ.sb_mono (le_inf (hm inf_le_left) (hm inf_le_right)))

theorem sub_inf_le (D : Sb X) {A B : Sb X} (h : A ≤ B) :
    ℓ.sb (B ⊓ D) - ℓ.sb (A ⊓ D) ≤ ℓ.sb B - ℓ.sb A := by
  linarith [ℓ.modular A D, ℓ.modular B D, ℓ.sb_mono (sup_le_sup_right h D)]

theorem sbDist_inf_left : ℓ.sbDist (A ⊓ D) (B ⊓ D) ≤ ℓ.sbDist A B :=
  ℓ.sbDist_nonexp (f := (· ⊓ D)) (fun _ _ h => inf_le_inf_right _ h)
    (fun _ _ h => ℓ.sub_inf_le D h) A B

theorem sbDist_inf_right : ℓ.sbDist (D ⊓ A) (D ⊓ B) ≤ ℓ.sbDist A B := by
  simpa only [inf_comm D] using ℓ.sbDist_inf_left A B D

theorem sbDist_inf (E : Sb X) :
    ℓ.sbDist (A ⊓ D) (B ⊓ E) ≤ ℓ.sbDist A B + ℓ.sbDist D E :=
  (ℓ.sbDist_triangle _ (B ⊓ D) _).trans
    (add_le_add (ℓ.sbDist_inf_left ..) (ℓ.sbDist_inf_right ..))

theorem sub_sup_le (D : Sb X) {A B : Sb X} (h : A ≤ B) :
    ℓ.sb (B ⊔ D) - ℓ.sb (A ⊔ D) ≤ ℓ.sb B - ℓ.sb A := by
  linarith [ℓ.modular A D, ℓ.modular B D, ℓ.sb_mono (inf_le_inf_right D h)]

theorem sbDist_sup_left : ℓ.sbDist (A ⊔ D) (B ⊔ D) ≤ ℓ.sbDist A B :=
  ℓ.sbDist_nonexp (f := (· ⊔ D)) (fun _ _ h => sup_le_sup_right h _)
    (fun _ _ h => ℓ.sub_sup_le D h) A B

theorem sbDist_sup_right : ℓ.sbDist (D ⊔ A) (D ⊔ B) ≤ ℓ.sbDist A B := by
  simpa only [sup_comm D] using ℓ.sbDist_sup_left A B D

theorem sbDist_sup (E : Sb X) :
    ℓ.sbDist (A ⊔ D) (B ⊔ E) ≤ ℓ.sbDist A B + ℓ.sbDist D E :=
  (ℓ.sbDist_triangle _ (B ⊔ D) _).trans
    (add_le_add (ℓ.sbDist_sup_left ..) (ℓ.sbDist_sup_right ..))

theorem sbDist_push (f : Mor X Y) (A B) :
    ℓ.sbDist (f.push A) (f.push B) ≤ ℓ.sbDist A B := by
  refine ℓ.sbDist_nonexp f.push_mono (fun A B h => ?_) _ _
  rw [← ℓ.sb_push_add f B, ← ℓ.sb_push_add f A]
  linarith [ℓ.sb_mono (inf_le_inf_right f.ker h)]

theorem sbDist_pull (f : Mor X Y) (A B) :
    ℓ.sbDist (f.pull A) (f.pull B) ≤ ℓ.sbDist A B := by
  refine ℓ.sbDist_nonexp f.pull_mono (fun A B h => ?_) _ _
  rw [ℓ.sb_pull, ℓ.sb_pull, add_sub_add_right_eq_sub]
  exact ℓ.sub_inf_le _ h

@[simp] theorem sbDist_prod (U V : Sb Y) :
    ℓ.sbDist (A.prod U) (B.prod V) = ℓ.sbDist A B + ℓ.sbDist U V := by
  have : A.prod U ⊓ B.prod V = (A ⊓ B).prod (U ⊓ V) :=
    Sb.ext fun _ => and_and_and_comm
  simp only [sbDist_eq, this, sb_prod]
  linarith

end Length
end OAI.NumberTheory.Langlands
