module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreCall

/-!
# Call inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

lemma mean_mono {F G : BS A} (h : F ≤ G) : F.mean ≤ G.mean :=
  div_le_div_of_nonneg_right (Score.mean_monotone F.l1 G.l1 h) A.rk_pos.le

variable (F G H K : BS A)

lemma mean_modular : (F ⊔ G).mean + (F ⊓ G).mean = F.mean + G.mean := by
  unfold mean Score.nmean
  rw [← add_div, ← add_div, sup_s, inf_s, Score.mean_sup_add_inf F.l1 G.l1]

lemma mean_addConst (t : ℝ) : (F.addConst t).mean = F.mean + t := by
  unfold mean Score.nmean
  rw [addConst_s, Score.addConst_eq_add, Score.mean_add F.l1 (Score.bounded_constant t).l2.l1,
    Score.mean_constant, add_div, mul_div_cancel_left₀ _ A.rk_pos.ne']

lemma call_nonneg (t : ℝ) : 0 ≤ F.call G t :=
  sub_nonneg.mpr (mean_mono le_sup_left)

lemma call_mono {G H : BS A} (h : G ≤ H) (t : ℝ) : F.call G t ≤ F.call H t :=
  sub_le_sub (mean_mono (sup_le_sup le_rfl h)) le_rfl

lemma call_of_le {F G : BS A} (h : F ≤ G) : G.call F 0 = 0 := by
  rw [call, addConst_zero, sup_eq_left.mpr h, sub_self]

lemma call_shift (t u : ℝ) :
    (F.addConst (t+u) ⊔ G.addConst u).mean - (F.addConst (t+u)).mean = F.call G t := by
  rw [← addConst_addConst, ← sup_addConst, mean_addConst, mean_addConst, call]
  ring

lemma mean_gain {F G : BS A} (h : F ≤ G) (H : BS A) :
    (G ⊔ H).mean - G.mean ≤ (F ⊔ H).mean - F.mean := by
  linarith [mean_modular G H, mean_modular F H,
    mean_mono (inf_le_inf h (le_refl H))]

lemma call_triangle (t u : ℝ) :
    F.call H (t+u) ≤ F.call G t + G.call H u := by
  rw [← F.call_shift G t u]
  unfold call
  generalize F.addConst (t+u) = L
  generalize G.addConst u = M
  linarith [mean_gain (show M ≤ L ⊔ M from le_sup_right) H,
    mean_mono (show L ⊔ H ≤ L ⊔ M ⊔ H from sup_le_sup le_sup_left le_rfl)]

lemma call_sup (t : ℝ) :
    (F ⊔ G).call (H ⊔ K) t ≤ F.call H t + G.call K t := by
  unfold call
  rw [sup_addConst, ← sup_assoc]
  generalize F.addConst t = L
  generalize G.addConst t = M
  linarith [mean_gain (show M ≤ L ⊔ M ⊔ H from le_sup_right.trans le_sup_left) K,
    mean_gain (show L ≤ L ⊔ M from le_sup_left) H]

lemma call_scale {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (F.scale r).call (G.scale r) (r*a) = r * F.call G a := by
  unfold call
  rw [← scale_addConst _ hr, ← sup_scale _ _ hr, mean_scale _ hr, mean_scale _ hr]
  ring

lemma call_mix {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    (F.mix G t).call (H.mix K t) a ≤ (1-t) * F.call H a + t * G.call K a := by
  unfold call
  rw [← mix_addConst _ _ ht, mean_mix _ _ ht]
  have h : (F.addConst a).mix (G.addConst a) t ⊔ H.mix K t ≤
      (F.addConst a ⊔ H).mix (G.addConst a ⊔ K) t :=
    sup_le (mix_le le_sup_left le_sup_left t) (mix_le le_sup_right le_sup_right t)
  refine (sub_le_sub (mean_mono h) le_rfl).trans_eq ?_
  rw [mean_mix _ _ ht]; ring

section
variable {ι : Type*}

lemma call_roof [Fintype ι] [Nonempty ι] (X Y : ι → BS A) (t : ℝ) :
    (roof X).call (roof Y) t ≤ ∑ i, (X i).call (Y i) t := by
  unfold roof
  suffices ∀ s : Finset ι, ∀ ne : s.Nonempty,
      (s.sup' ne X).call (s.sup' ne Y) t ≤ ∑ i ∈ s, (X i).call (Y i) t from this _ _
  intro s ne
  induction ne using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s notin ns ih =>
      rw [Finset.sum_cons, Finset.sup'_cons ns, Finset.sup'_cons ns]
      exact (call_sup ..).trans (add_le_add le_rfl ih)
end

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
