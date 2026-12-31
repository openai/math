module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PenMist
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Leaf.LeafBS
import OAI.NumberTheory.Langlands.ClearRank
import OAI.NumberTheory.Langlands.RankSubScore
import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Finite precision readings from ideal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link Real
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {A B C D : Type} {X Y Z W : Reg R}

namespace Pen
variable (l : Pen)

def score (X : Reg R) (F : Score X.Cut) : BS X :=
  ⟨F.map _ l.mono, ⟨_, _, l.capped_marked⟩⟩

omit [NeutralTensor R] in
lemma clean_score {F : Score X.Cut} (h : Free X.b F) (m : Mist F) :
    (l.score X F).Clean := by
  constructor
  · exact Score.Over.map X.neutral.isRankSub_clear h _ l.mono
  · exact Score.finiteStep_map F l.mono l.finite
  · change (F.map _ l.mono).mean / _ = 0
    rw [l.marked_mean m, zero_div]

end Pen

private lemma d2_prod (p : Leaf T A X) (q : Leaf T B Y)
    {F G : Score X.Cut} {H K : Score Y.Cut} (hf : F.L2) (hg : G.L2)
    (hh : H.L2) (hk : K.L2) :
    (F.tensor H).d2 (G.tensor K) ≤ F.d2 G + H.d2 K := by
  refine (Score.d2_triangle (hf.tensor _ hh) (hg.tensor (Sb.pair ..) hh) (hg.tensor _ hk)).trans ?_
  rw [IndepPair.d2_tensor_left, IndepPair.d2_tensor_right,
      p.rk_top, q.rk_top, sqrt_one, one_mul, one_mul]

namespace RawInk
variable (r : RawInk T)

def finish : Ink T where
  w := r.w
  err p g F := (r.f p g).d2 F.s
  scan p g l := l.score _ (r.f p g)

lemma finish_good : r.finish.Good where
  pos := r.pos
  clean_scan p g l := l.clean_score (r.free p g) (r.mist p g)
  capped_scan _ _ l := l.capped_marked
  mv_scan p q g l e := by
    apply BS.ext
    dsimp only [finish, BS.mv, Pen.score]
    rw [← r.via p q]
    exact RankHom.mapScore_map ..
  scan_tensor_zero p q g l := by
    apply BS.ext
    dsimp only [finish, BS.tensor, Pen.score, BS.zero_s]
    rw [← r.after]
    simp only [Score.tensor, IndepPair.tensor_zero, RankHom.mapScore_map]
  opposite_scan p g l := by
    obtain ⟨G, hf, hm, hop⟩ := r.opp p g
    exact ⟨_, l.clean_score hf hm, BS.ext (l.add_marked hop)⟩
  err_zero p := by
    intro g hg
    change radius (r.f p g) = √(volumeRate r.w _)
    rw [← r.radius_eq p g hg, radius, sqrt_sq (Score.d2_nonneg ..)]
  err_triangle p g F G := by
    rw [p.d_eq]
    exact Score.d2_triangle (r.mist p g).l2 G.l2 F.l2
  err_mv p q g F e := by
    have h := r.via p q (fun a => g (e a)) e
    simp only [Equiv.apply_symm_apply] at h
    dsimp only [finish, BS.mv]
    rw [← h, IsoA.score, IsoA.score, RankHom.d2_mapScore]
    change √(1:ℝ) * _ = _
    rw [sqrt_one, one_mul]
  err_tensor p q := by
    intro g h F G hg hh
    dsimp only [finish, BS.tensor]
    rw [← r.tensor p q g h hg hh]
    exact d2_prod p q (r.mist ..).l2 F.l2 (r.mist ..).l2 G.l2
  d_le_err p := by
    intro g h F G hg hh
    dsimp only [finish]
    rw [p.d_eq, Score.d2_comm (r.f p g) F.s]
    linarith [Score.d2_triangle F.l2 (r.mist p g).l2 G.l2,
              Score.d2_triangle (r.mist p g).l2 (r.mist p h).l2 G.l2, r.bound p g h hg hh]
  err_scan p g l := by
    intro a ha hc
    exact l.d2_marked (r.mist ..) ha ((mul_le_mul_of_nonneg_right (r.radius_le ..) ha.le).trans hc)
  call_scan p := by
    intro g h l a t hg hh ha ht hv
    rw [BS.call, p.mean_eq, p.mean_eq, BS.sup_s, sup_comm, BS.addConst_s,
        ← Score.callPayoff_diffLaw (BS.l1 _) (BS.l1 _)]
    refine l.call_marked (r.diff p h g) ha ht ?_
    rw [Score.d2_comm]
    refine le_trans ?_ hv
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Score.d2_nonneg ..)
      (r.bound p g h hg hh) 2) (by linarith)
end RawInk
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
