module

public import OAI.NumberTheory.Langlands.RankStairScore
public import OAI.NumberTheory.Langlands.Normalized
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.Score.PiPairLaw
import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.SliceLaw

/-!
# Centering on a staircase

Grade scores and translate by a prescribed value per bin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Score

variable {Λ : Type*} [CompleteLattice Λ] [Ranked Λ] [CutOK Λ]
    {F G : Score Λ}

private theorem diff_shift (F G : Score Λ) (t : ℝ) :
    (F.addConst t).diffLaw (G.addConst t) = F.diffLaw G := by
  have a := F.realizes_fst G
  have b := F.realizes_snd G
  rw [(a.addConst t).diffLaw (b.addConst t), a.diffLaw b]
  simp

private theorem pair_shift (hf : F.L2) (hg : G.L2) (t : ℝ) :
    (F.addConst t).pair (G.addConst t) =
      F.pair G + t*F.mean + t*G.mean + rk (⊤ : Λ) * t^2 := by
  have a := F.realizes_fst G
  have b := F.realizes_snd G
  have ha := (a.integrable hf.l1).const_mul t
  have hb := (b.integrable hg.l1).const_mul t
  have hab := a.integrable_mul b hf hg
  have c : (∫ _ : ℝ × ℝ, t^2 ∂(F.pairGrid G).law) = rk (⊤ : Λ) * t^2 := by simp
  erw [(a.addConst t).pair (b.addConst t), a.pair b, a.mean, b.mean, ← c,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hab ha,
    ← integral_add (hab.add ha) hb, ← integral_add ((hab.add ha).add hb) (integrable_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply]
  ring

namespace RankStair

variable {n : ℕ} (c : RankStair n Λ) (t : Fin n → ℝ)

def balance (F : Score Λ) : Score c.Gr :=
  Score.pi fun i => (F.slice (c.step i)).addConst (-t i)

@[simp] theorem coord_balance (F : Score Λ) (i) :
    (c.balance t F).coord i = (F.slice (c.step i)).addConst (-t i) := by
  simp [balance]

theorem l2_balance (hf : F.L2) : (c.balance t F).L2 :=
  (l2_pi _).mpr fun _ => (hf.slice _).addConst _

theorem coord_grade (F : Score Λ) (i) :
    (c.grade.mapScore F).coord i = F.slice (c.step i) :=
  Score.ext (by rfl)

theorem bounded_balance (hf : F.Bounded) : (c.balance t F).Bounded := by
  obtain ⟨R,hR⟩ := (Set.finite_range (fun i => |t i|)).bddAbove
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a-R,b+R, (inRange_iff_coord ..).mpr ?_⟩
  intro i
  rw [coord_balance, ← coord_grade]
  have h' : (c.grade.mapScore F).InRange a b := by
    constructor
    · rw [← c.grade.mapScore_constant]; exact fun t => c.grade.monotone (h.1 t)
    · rw [← c.grade.mapScore_constant]; exact fun t => c.grade.monotone (h.2 t)
  have hi := (inRange_iff_coord ..).mp h' i
  have hi' := abs_le.mp (show |t i| ≤ R from hR ⟨i,rfl⟩)
  exact (hi.addConst _).mono (by linarith) (by linarith)

private theorem diff_gr_sum (F G : Score c.Gr) :
    F.diffLaw G = ∑ i, (F.coord i).diffLaw (G.coord i) := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  ext s hs
  rw [diffLaw, pairLaw_eq_sum, Measure.map_apply hm hs, Measure.finsetSum_apply,
    Measure.finsetSum_apply]
  simp only [diffLaw, Measure.map_apply hm hs]

private theorem diff_balance (F G : Score Λ) :
    (c.balance t F).diffLaw (c.balance t G) =
      (c.grade.mapScore F).diffLaw (c.grade.mapScore G) := by
  simp only [diff_gr_sum, coord_balance, diff_shift, coord_grade]

theorem gr_top : rk (⊤ : c.Gr) = rk (⊤ : Λ) := by
  simpa [c.grade.map_top] using c.grade.rk_apply ⊤

theorem nmean_balance_sub (hf : F.L2) (hg : G.L2) :
    (c.balance t F).nmean - (c.balance t G).nmean = F.nmean - G.nmean := by
  unfold nmean
  rw [gr_top, ← sub_div, ← sub_div,
    ← integral_id_diffLaw (c.l2_balance t hf).l1 (c.l2_balance t hg).l1, diff_balance,
    integral_id_diffLaw (c.grade.l2_mapScore hf).l1 (c.grade.l2_mapScore hg).l1,
    RankMono.mean_mapScore, RankMono.mean_mapScore, grade_scale, one_mul, one_mul]

theorem nd2_balance (hf : F.L2) (hg : G.L2) :
    (c.balance t F).nd2 (c.balance t G) ≤ F.nd2 G := by
  apply le_of_sq_le_sq _ (nd2_nonneg ..)
  rw [nd2_sq_eq, nd2_sq_eq, gr_top, d2_sq_eq_diffLaw, diff_balance, ← d2_sq_eq_diffLaw]
  refine div_le_div_of_nonneg_right ?_ (rk_nonneg _)
  simpa using c.grade.d2_sq_le hf hg

theorem nd2_balance_eq (hf : c.Compatible F) (G : Score Λ) :
    (c.balance t F).nd2 (c.balance t G) = F.nd2 G := by
  rw [← sq_eq_sq₀ (nd2_nonneg ..) (nd2_nonneg ..), nd2_sq_eq, nd2_sq_eq, gr_top,
    d2_sq_eq_diffLaw, diff_balance, ← d2_sq_eq_diffLaw, hf.d2_grade]

theorem nd1_balance_eq (hf : c.Compatible F) (G : Score Λ) :
    (c.balance t F).nd1 (c.balance t G) = F.nd1 G := by
  rw [nd1, nd1, gr_top, d1_eq_diffLaw, diff_balance, d1_eq_diffLaw]
  unfold diffLaw
  rw [hf.pairLaw_grade]

theorem pair_balance_le {Q : Score Λ} (hf : F.L2) (hg : G.L2) (hq : Q.L2)
    (h : ∀ i, let e := c.step i
         (F.slice e).mean = (G.slice e).mean ∧
         (F.slice e).pair (Q.slice e) ≤ (G.slice e).pair (Q.slice e)) :
    (c.balance t F).npair (c.balance t Q) ≤ (c.balance t G).npair (c.balance t Q) := by
  rw [npair, npair, pair_eq_sum (c.l2_balance t hf) (c.l2_balance t hq),
    pair_eq_sum (c.l2_balance t hg) (c.l2_balance t hq)]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (rk_nonneg _)
  rw [coord_balance, coord_balance, coord_balance,
    pair_shift (hf.slice _) (hq.slice _), pair_shift (hg.slice _) (hq.slice _), (h i).1]
  linarith [(h i).2]


structure Bins (δ : ℝ) (F : Score Λ) : Prop where
  level : ∀ i, ∃ s, F.ge s = c i
  bottom : ∀ i, F.ge (t i) = c i.succ
  top : ∀ i, F.ge (t i + δ) = c i.castSucc

variable {c t} {δ : ℝ}

theorem Bins.residual (h : c.Bins t δ F) : (c.balance t F).InRange 0 δ := by
  refine (inRange_iff_coord ..).mpr fun i => ?_
  rw [coord_balance, ← coord_grade]
  have hi := coord_grade_inRange i (h.bottom i).symm.le (h.top i).le
  simpa using hi.addConst (-t i)

omit [Ranked Λ] [CutOK Λ] in
theorem exists_bins (hf : F.Bounded) (hd : 0 < δ) :
    ∃ n, ∃ c : RankStair n Λ, ∃ t, c.Bins t δ F := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨m,hm⟩ := exists_nat_gt ((b+1-a)/δ)
  rw [div_lt_iff₀ hd] at hm
  let s (i : Fin (m+1)) := b + 1 - (i.val : ℝ) * δ
  let r : RankStair m Λ :=
    { toFun := fun i => F.ge (s i)
      monotone := by
        intro i j hij
        apply F.ge_antitone
        exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val ≤ j.val from hij)) hd.le)
      first := h.ge_eq_bot (by simp [s])
      last := h.ge_eq_top (by simp [s]; linarith) }
  refine ⟨m,r,fun i => s i.succ, fun i => ⟨_, rfl⟩, fun i => rfl, fun i => ?_⟩
  change F.ge _ = F.ge _
  congr 1
  simp [s]
  ring

end OAI.NumberTheory.Langlands.RankStair
