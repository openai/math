module

public import OAI.NumberTheory.Langlands.BiproductWidth
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Leading coefficients and support formula

Pairing with a charge is the minimum over sector orders of the
pairing after grading. Under grading, the charge is unchanged,
pairing can increase, and is exact for antitone charges. Also,
distances contract.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open Combinatorics.Langlands

open _root_.MeasureTheory

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {I : Type*} {X : I → C}

section

variable [Finite I] {F : Score (Sb (bipro X))}

theorem L1.head (hF : F.L1) (o : LinearOrder I) (i : I) : (F.head o i).L1 :=
  (l1_iff_coord _).mp ((Sb.headMono X o).l1_mapScore hF) i

theorem L2.head (hF : F.L2) (o : LinearOrder I) (i : I) : (F.head o i).L2 :=
  (l2_iff_coord _).mp ((Sb.headMono X o).l2_mapScore hF) i

theorem l2_charge (X : I → C) (x : I → ℝ) : (charge X x).L2 :=
  (l2_direct _).mpr fun i => (bounded_constant (x i)).l2

end

theorem abs_sub_mean_le_d1 {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score L} (hf : F.L1) (hg : G.L1) :
    |F.mean - G.mean| ≤ F.d1 G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  rw [rf.mean, rg.mean, ← integral_sub (rf.integrable hf) (rg.integrable hg), rf.d1 rg]
  exact abs_integral_le_integral_abs

variable [Fintype I] {F G : Score (Sb (bipro X))}

theorem sum_mean_head (hF : F.L1) (o : LinearOrder I) :
    ∑ i, (F.head o i).mean = F.mean := by
  let p := Sb.headMono X o
  have a : (p.mapScore F).mean = F.mean := by simp [p, RankMono.mean_mapScore]
  exact (mean_eq_sum (p.l1_mapScore hF)).symm.trans a

theorem sum_support (hF : F.L1) (o : LinearOrder I) :
    ∑ i, F.support o i = F.nmean := by
  unfold support nmean
  rw [← Finset.sum_div, sum_mean_head hF, Sb.rk_top]

theorem sum_d1_head_le (hF : F.L1) (hG : G.L1) (o : LinearOrder I) :
    ∑ i, (F.head o i).d1 (G.head o i) ≤ F.d1 G := by
  have h := fun i => integrable_rdist_ge (hF.head o i) (hG.head o i)
  simp only [d1_eq_integral, ← integral_finsetSum _ (fun i _ => h i)]
  apply integral_mono (integrable_finsetSum _ fun i _ => h i) (integrable_rdist_ge hF hG)
  intro t
  simpa only [rdist_pi, Sb.scale_headMono, one_mul] using!
    (Sb.headMono X o).rdist_le (F.ge t) (G.ge t)

theorem sum_d2_head_sq_le (hF : F.L2) (hG : G.L2) (o : LinearOrder I) :
    ∑ i, (F.head o i).d2 (G.head o i) ^ 2 ≤ F.d2 G ^ 2 := by
  have h := (Sb.headMono X o).d2_sq_le hF hG
  rw [Sb.scale_headMono, one_mul,
    d2_sq_eq_sum (RankMono.l2_mapScore _ hF) (RankMono.l2_mapScore _ hG)] at h
  exact h

theorem sum_abs_support_sub_le (hF : F.L1) (hG : G.L1) (o : LinearOrder I) :
    ∑ i, |F.support o i - G.support o i| ≤ F.nd1 G := by
  have h := (len C).nonneg (bipro X)
  unfold support nd1
  simp only [← sub_div, abs_div, abs_of_nonneg h, ← Finset.sum_div, Sb.rk_top]
  apply div_le_div_of_nonneg_right _ h
  exact le_trans (Finset.sum_le_sum fun i _ => abs_sub_mean_le_d1
    (hF.head o i) (hG.head o i)) (sum_d1_head_le hF hG o)

private theorem after_grade (hF : F.L2) (o : LinearOrder I) (x : I → ℝ) :
    ((Sb.headMono X o).mapScore F).pair ((Sb.headMono X o).mapScore (charge X x))
       / len C (bipro X) = ∑ i, x i * F.support o i := by
  rw [pair_eq_sum (RankMono.l2_mapScore _ hF)
    (RankMono.l2_mapScore _ (l2_charge X x)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change (F.head o i).pair ((charge X x).head o i) / _ = _
  rw [head_charge, pair_constant, support, ← mul_div_assoc, mul_comm (x i)]

theorem npair_charge_le (hF : F.L2) (o : LinearOrder I) (x : I → ℝ) :
    F.npair (charge X x) ≤ ∑ i, x i * F.support o i := by
  rw [← after_grade hF, npair, Sb.rk_top]
  refine div_le_div_of_nonneg_right ?_ ((len C).nonneg _)
  simpa using (Sb.headMono X o).pair_le hF (l2_charge X x)

theorem npair_charge_eq (hF : F.L2) (o : LinearOrder I) {x : I → ℝ} (hx : Antitone x) :
    F.npair (charge X x) = ∑ i, x i * F.support o i := by
  rw [← after_grade hF, npair, Sb.rk_top, RankMono.pair_mapScore,
    Sb.scale_headMono, one_mul]
  intro s t
  rw [ge_charge]
  funext i
  exact Sb.head_inf_face (F.ge s) o (fun _ _ h h' => le_trans h' (hx h)) i

theorem le_width (hF : F.L2) (o p : LinearOrder I) (x : I → ℝ) :
    ∑ i, x i * (F.support p i - F.support o i) ≤ F.width x := by
  have a := npair_charge_le hF o x
  have b := npair_charge_le hF p (-x)
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at b
  simp only [width, mul_sub, Finset.sum_sub_distrib]
  linarith


theorem exists_antitone_order {α β : Type*} [LinearOrder β] (x : α → β) :
    ∃ _ : LinearOrder α, Antitone x := by
  classical
  let : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let f (i : α) : Lex (βᵒᵈ × α) := toLex (OrderDual.toDual (x i), i)
  refine ⟨LinearOrder.lift' f fun _ _ h => congr_arg (fun a => (ofLex a).2) h, ?_⟩
  intro i j h
  change OrderDual.toDual (x i) ≤ OrderDual.toDual (x j)
  rcases Prod.Lex.le_iff.mp (show f i ≤ f j from h) with h|h
  · exact h.le
  · exact h.1.le

theorem width_eq (hF : F.L2) (o : LinearOrder I) {x : I → ℝ} (hx : Antitone x)
    (p : LinearOrder I) (hx' : Antitone (-x)) :
    F.width x = ∑ i, x i * (F.support p i - F.support o i) := by
  rw [width, npair_charge_eq hF o hx, npair_charge_eq hF p hx']
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

theorem exists_width_eq (x : I → ℝ) : ∃ o p : LinearOrder I,
    ∀ F : Score (Sb (bipro X)), F.L2 →
      F.width x = ∑ i, x i * (F.support p i - F.support o i) := by
  obtain ⟨o, ho⟩ := exists_antitone_order x
  obtain ⟨p, hp⟩ := exists_antitone_order (-x)
  exact ⟨o, p, fun _ hF => width_eq hF o ho p hp⟩

end OAI.NumberTheory.Langlands.Score
