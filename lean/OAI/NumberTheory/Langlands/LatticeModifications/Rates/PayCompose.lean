module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic
import OAI.NumberTheory.Langlands.FB.FBTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import Mathlib.Data.Fintype.EquivFin

/-!
# Composition of payments
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C]
variable {X Y : C}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ι → Sb X}
variable {H m m' tol tol' : ℝ} {l l' u u' : ι → ℝ}

theorem Pays.mono (h : Pays H s m l u tol)
    (hm : 0 ≤ m) (hm' : m' ≤ m) (hl : l' ≤ l) (hu : u ≤ u')
    (ht : tol ≤ tol') :
    Pays H s m' l' u' tol' := by
  intro B r r'
  apply le_trans ?_ ((h B r r').trans ?_)
  · apply mul_le_mul hm' _ (gap_nonneg ..) hm
    apply (gap_mono_left _ _).trans (gap_anti_right _ _)
    · exact Finset.sup_mono_fun fun i _ => spend_anti (hu i) _
    · exact Finset.sup_mono_fun fun i _ => spend_anti (hl i) _
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg
      fun i _ => add_nonneg (thick_nonneg _) (thick_nonneg _)))

variable [TailTensor C]

/-- Enlarging the source (lifting samples). -/
theorem Pays.of_push (f : Mor X Y)
    (h : Pays H (fun i => f.push (s i)) m l u tol) :
    Pays H s m l u tol := by
  intro B r r'
  apply (h B r r').trans
  refine add_le_add ?_ le_rfl
  have hx := (f ▷ₐ win H B).gap_push
    (Finset.univ.sup fun i => (s i).tensor (r' i))
    (Finset.univ.sup fun i => (s i).tensor (r i))
  simpa only [push_fin_sup, Sb.push_tensor, Mor.aid_push] using hx

/-- Transport by an isomorphism. -/
theorem Pays.iso (h : Pays H s m l u tol) (f : IsoA X Y) :
    Pays H (fun i => f.hom.push (s i)) m l u tol := by
  apply Pays.of_push f.inv
  simpa only [← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]


omit [Fintype ι] in
theorem tensor_fin_sup (S : Sb X) (I : Finset ι) (w : ι → Sb Y) :
    S.tensor (I.sup w) = I.sup fun i => S.tensor (w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I _ ih => simp only [Finset.sup_insert, Sb.tensor_sup, ih]

/-- The same test on a reindexing of the array, allowing repetitions. -/
theorem Pays.reindex (h : Pays H s m l u tol) (ht : 0 ≤ tol) (a : κ → ι) :
    Pays H (s ∘ a) m (l ∘ a) (u ∘ a) tol := by
  classical
  intro B r r'
  let I (i : ι) := Finset.univ.filter fun j => a j = i
  have reg {Z : C} (w : κ → Sb (win H B)) (g : ι → Sb (win H B) → Sb Z)
      (hg : ∀ i (T : Finset κ), g i (T.sup w) = T.sup fun j => g i (w j)) :
      (Finset.univ.sup fun i => g i ((I i).sup w)) =
        Finset.univ.sup fun j => g (a j) (w j) := by
    simp_rw [hg]
    refine le_antisymm (Finset.sup_le fun i _ => Finset.sup_le fun j hj => ?_)
      (Finset.sup_le fun j _ => ?_)
    · rw [← (Finset.mem_filter.mp hj).2]
      exact Finset.le_sup (f := fun k => g (a k) (w k)) (Finset.mem_univ j)
    · exact (Finset.le_sup (f := fun k => g (a j) (w k))
        (show j ∈ I (a j) by simp [I])).trans
          (Finset.le_sup (f := fun i => (I i).sup fun k => g i (w k)) (Finset.mem_univ _))
  have hc := h B (fun i => (I i).sup r) (fun i => (I i).sup r')
  rw [reg r (fun i => spend (l i)) (fun _ _ => spend_sup ..),
      reg r' (fun i => spend (u i)) (fun _ _ => spend_sup ..),
      reg r (fun i => (s i).tensor) (fun _ _ => tensor_fin_sup ..),
      reg r' (fun i => (s i).tensor) (fun _ _ => tensor_fin_sup ..)] at hc
  refine hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht))
  rw [← Finset.sum_fiberwise Finset.univ a (fun j => thick (r j) + thick (r' j))]
  exact Finset.sum_le_sum fun i _ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (thick_fin_sup ..) (thick_fin_sup ..)

/-- Uniform additional fee (both prices), assuming nonnegative base prices. -/
theorem Pays.raise (h : Pays H s m l u tol) (htol : 0 ≤ tol) (hl : 0 ≤ l) (hu : 0 ≤ u)
    {t : ℝ} (ht : 0 ≤ t) :
    Pays H s m (fun i => l i + t) (fun i => u i + t) tol := by
  intro B r r'
  simp_rw [fun i => spend_add (hu i) ht (r' i), fun i => spend_add (hl i) ht (r i)]
  refine (h B (fun i => spend t (r i)) (fun i => spend t (r' i))).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ htol))
  · simp_rw [tensor_spend_right, ← spend_sup]
    exact Mor.gap_push ..
  · exact Finset.sum_le_sum fun _ _ =>
      add_le_add (thick_push_le ..) (thick_push_le ..)

omit [LocalCore C] [TailTensor C] in
theorem Pays.test_left (h : Pays H s m l u tol) (B : FB C)
    (r r' : ι → Sb (win H B)) :
    m * gap (Finset.univ.sup fun i => spend (u i) (r' i))
        (Finset.univ.sup fun i => spend (l i) (r i)) ≤
      gap (Finset.univ.sup fun i => (r' i).tensor (s i))
        (Finset.univ.sup fun i => (r i).tensor (s i)) +
      tol * ∑ i, (thick (r i) + thick (r' i)) := by
  apply (h B r r').trans
  refine add_le_add ?_ le_rfl
  have hx := (tBraid (win H B) X).hom.gap_push
    (Finset.univ.sup fun i => (r' i).tensor (s i))
    (Finset.univ.sup fun i => (r i).tensor (s i))
  simpa only [push_fin_sup, Sb.braid_push_tensor] using hx

variable [Subsingleton (Eval C)]

/-- Two payments. Price parameters nonnegative (if necessary clamp first).
Only the second sample array needs a thickness bound. -/
theorem Pays.tensor {D : FB C} {w : ι → Sb (win H D)} {M : ℝ}
    (h : Pays H s m l u tol)
    (h' : Pays H w m' l' u' tol')
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hl' : 0 ≤ l') (hu' : 0 ≤ u')
    (hm : 0 ≤ m) (ht : 0 ≤ tol) (ht' : 0 ≤ tol')
    (hM : ∀ i, thick (w i) ≤ M) :
    Pays H (fun i => (s i).tensor (w i)) (m*m') (l+l') (u+u') (tol*M + m*tol') := by
  intro B r r'
  have h₁ := h' B (fun i => spend (l i) (r i)) (fun i => spend (u i) (r' i))
  have el (i) : spend (l' i) (spend (l i) (r i)) = spend ((l+l') i) (r i) := by
    rw [← spend_add (hl' i) (hl i), add_comm]
    rfl
  have eu (i) : spend (u' i) (spend (u i) (r' i)) = spend ((u+u') i) (r' i) := by
    rw [← spend_add (hu' i) (hu i), add_comm]
    rfl
  simp_rw [el, eu, tensor_spend_right] at h₁
  have h₂ := h (D ⊗ₒ B) (fun i => (w i).tensor (r i)) (fun i => (w i).tensor (r' i))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₁ hm).trans
  rw [mul_add, add_mul, ← add_assoc]
  refine add_le_add (h₂.trans (add_le_add ?_ ?_)) ?_
  · have h₃ := (tAssoc X (win H D) (win H B)).hom.gap_push
      (Finset.univ.sup fun i => ((s i).tensor (w i)).tensor (r' i))
      (Finset.univ.sup fun i => ((s i).tensor (w i)).tensor (r i))
    simp_rw [push_fin_sup, Sb.assoc_push_tensor] at h₃
    exact h₃
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_add]
    exact add_le_add
      ((thick_tensor ..).trans (mul_le_mul_of_nonneg_right (hM i) (thick_nonneg _)))
      ((thick_tensor ..).trans (mul_le_mul_of_nonneg_right (hM i) (thick_nonneg _)))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ => add_le_add (thick_push_le ..) (thick_push_le ..))
      (mul_nonneg hm ht')

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
