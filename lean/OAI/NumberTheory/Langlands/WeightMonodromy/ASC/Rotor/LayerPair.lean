module

public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.Order.SupIndep
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Union

/-!
# Pairing a wound cut against a static score

Suppose each label's wound piece has the correct CDF when probed
by marker cuts. Layer integration against any marker score
recovers the piecewise pairing. We only need a lower bound on the
sum, so no exact-intersection lemma for joins is needed.
-/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open Langlands

open MeasureTheory

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {ι : Type*} [Fintype ι]

theorem sum_pair_le_coil (piece : ι → M) (direct : iSupIndep piece)
    (age : ι → Score L) (ok : ∀ i, (age i).L2)
    (mark : RankHom L M) (w : ℝ)
    (cdf : ∀ i u, rk (piece i ⊓ mark u) = w * (age i).pair (.ind u))
    (F : Score L) (hF : F.L2) :
    w * ∑ i, (age i).pair F ≤ (Score.ind (⨆ i, piece i)).pair (mark.mapScore F) := by
  let x := ⨆ i, piece i
  have total : rk x = ∑ i, w * (age i).mean := by
    rw [show rk x = ∑ i, rk (piece i) from direct.rk_iSup]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using cdf i ⊤
  have sub (u : L) : ∑ i, w * (age i).pair (.ind u) ≤ rk (x ⊓ mark u) := by
    have di : iSupIndep (fun i => piece i ⊓ mark u) := direct.mono (fun _ => inf_le_left)
    simp_rw [← cdf]
    rw [← di.rk_iSup]
    exact rk_mono (iSup_le (fun i => inf_le_inf_right _ (le_iSup piece i)))
  obtain ⟨hin, eq⟩ := Score.pair_ind_by_layer (hF.mapScore mark).l1 x
  rw [Score.pair_comm, eq]
  simp_rw [fun i => ((ok i).pair_by_layer hF).2]
  have hs (i : ι) (_ : i ∈ Finset.univ) := ((ok i).pair_by_layer hF).1
  rw [← integral_finsetSum _ hs, ← integral_const_mul]
  apply integral_mono ((integrable_finsetSum _ hs).const_mul _) hin
  intro t
  simp only [Score.pairLayer, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, RankHom.ge_mapScore]
  by_cases h : t ≤ 0
  · simpa [h, total] using sub (F.ge t)
  · simpa [h] using sub (F.ge t)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
