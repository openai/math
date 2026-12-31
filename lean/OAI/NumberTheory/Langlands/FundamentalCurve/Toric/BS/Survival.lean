module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRank
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Survival functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B : Reg R}

namespace BS
variable (F : BS A) (G : BS B)

def sur (t : ℝ) : ℝ := nrk (F.s.ge t)

lemma sur_mv (e : Link A B) (t) : (F.mv e).sur t = F.sur t := by
  unfold sur nrk
  rw [B.rk_top, A.rk_top, ← e.rank]
  congr 1
  exact (len R.G).sb_push_monic e.iso.hom_monic _

lemma sur_zero (t) : (0 : BS A).sur t = if t ≤ 0 then 1 else 0 := by
  change nrk ((Score.constant (L := A.Cut) 0).ge t) = _
  rw [Score.ge_constant]; split
  · exact div_self A.rk_pos.ne'
  · simp [nrk]

lemma sur_shift (u t) : (F.addConst u).sur t = F.sur (t-u) := by
  unfold sur; rw [addConst_s, Score.ge_addConst]

private def totals (f : ℝ → ℝ) (t : ℝ) := Integrable f ∧ (∫ x, f x) = t

private theorem totals.sub {f g : ℝ → ℝ} {t u} (hf : totals f t) (hg : totals g u) :
    totals (fun x => f x - g x) (t-u) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma ordered {H K : BS A} (h : H ≤ K) :
    totals (fun t => K.sur t - H.sur t) (K.mean-H.mean) := by
  have e : (fun t => K.sur t - H.sur t) =
      fun t => rdist (H.s.ge t) (K.s.ge t) / rk (⊤ : A.Cut) := by
    ext t
    rw [rdist_of_le (h t), sub_div]
    rfl
  rw [e]
  refine ⟨(Score.integrable_rdist_ge H.l1 K.l1).div_const _, ?_⟩
  rw [integral_div, ← Score.d1_eq_integral]
  exact d₁_of_le h

private lemma baseline :
    totals (fun t => F.sur t - (if t ≤ 0 then 1 else 0)) F.mean := by
  let H := F ⊔ 0
  have h := (ordered (show 0 ≤ H from le_sup_right)).sub
    (ordered (show F ≤ H from le_sup_left))
  simpa [sur_zero] using h

private lemma diff_totals :
    totals (fun t => F.sur t - G.sur t) (F.mean-G.mean) := by
  simpa using (baseline F).sub (baseline G)

lemma integrable_sur_diff :
    Integrable (fun t => F.sur t - G.sur t) := (diff_totals F G).1

lemma integral_sur_diff :
    (∫ t, F.sur t - G.sur t) = F.mean-G.mean := (diff_totals F G).2

lemma mean_le_of_sur {F : BS A} {G : BS B} (h : ∀ t, F.sur t ≤ G.sur t) : F.mean ≤ G.mean := by
  rw [← sub_nonneg, ← integral_sur_diff]
  exact integral_nonneg fun t => sub_nonneg.mpr (h t)

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
