module

public import OAI.NumberTheory.Langlands.Search.Tile.CostProfile
import OAI.NumberTheory.Langlands.PairInd

/-!
# Witness covariance lower bound

The sampled target pixel comes from a raw tube contained in an exact spike
cut. On the pixel interval, pairing gain against the exact spike is therefore
at least the sampled value times width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald Packing

variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L]

abbrev Tag (g n : ℕ) := Labels g n × Win g n

variable {r : Run g n k}

def Book.tag (B : Book r) (l : r.Leaf) : Tag g n :=
  (B.labels l, l.shift)

def witScale (p : Cfg g n) : ℝ := T g n / p.σ

lemma witScale_pos (p : Cfg g n) (hc : 0 < p.c) : 0 < witScale p :=
  div_pos (T_pos' ..) (p.σ_pos hc)

variable [CutOK L]

private lemma gain_lower (t : Tube g n L) {F : Score L} {x : ℝ}
    (hf : F.InRange 0 1) (he : t.raw ≤ F.ge x) :
    x * t.width ≤ (Score.ind t.top).pair F - (Score.ind t.bot).pair F := by
  have h : F.L1 := (Score.Bounded.l2 ⟨_, _, hf⟩).l1
  have hs : .constant x ≤ F.slice t.le := by
    rw [← Score.ge_eq_top, Score.ge_slice]
    refine top_unique ?_
    rw [RankIcc.le_def, RankIcc.val_top, RankIcc.val_cut]
    exact sup_le le_sup_right (le_sup_of_le_left (le_inf he le_sup_right))
  rw [Score.pair_comm _ F, Score.pair_comm _ F, ← Score.mean_slice h t.le]
  have q := Score.mean_monotone (Score.bounded_constant _).l2.l1 (h.slice _) hs
  rw [Score.mean_constant, mul_comm] at q
  exact q

namespace Kits.Tuned

variable {K : Kits g n k} {w : World g n L} {p : Cfg g n}
  (h : K.Tuned w p) (hf : Fine g n)
  {F : Labels g n → Win g n → Score L} (hF : w.G.Fits p F)
  (B : Book r) (l : r.Leaf)
include h hf hF

lemma wit_pulse :
    (T g n : ℝ)^2 * sigmaRatio g n ≤
      K.pulse w B l (K.load p (witScale p) (F (B.labels l) l.shift)) := by
  let s := spike l.shift
  let z := K.load p (witScale p) (F (B.labels l) l.shift)
  let c := witScale p * sd p
  have hc : 0 < c := mul_pos (witScale_pos p h.c_pos) (hf.sd_pos p h.c_pos)
  have pix (e) : (c * sand g n) * s e ≤ K.diff w B l z (B.targetCell l e) := by
    have he : (K.tube w B l (B.targetCell l e)).raw ≤
        (F (B.labels l) l.shift).ge (s e) := by
      rw [← B.win_eq l e.1]
      exact h.target hF (B.valid l e.1) (K.on_target B l e) _
    rw [diff_load]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gain_lower _ (hF.inRange _ _) he)
        (h.toOK.gain_pos hf).le) hc.le)
    rw [h.toOK.tube_width (K.on_target B l e), ← h.toOK.width_gain]
    exact le_of_eq (by ring)
  have d : sand g n * ∑ e, s e * s e = 1 :=
    (hf.spike_dot l.shift l.shift).trans (overlap_self _)
  have u : c = T g n * sigmaRatio g n := by
    unfold c sd witScale
    rw [← mul_assoc, div_mul_cancel₀ _ (p.σ_pos h.c_pos).ne']
  calc
    _ = T g n * ∑ e, (c * sand g n) * (s e * s e) := by
      rw [← Finset.mul_sum, mul_assoc c, d, mul_one, u, sq, mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (T_pos' ..).le
      rw [mul_left_comm (c * _)]
      exact mul_le_mul_of_nonneg_left (pix e) (weight_nonneg ..)

end Kits.Tuned
end OAI.NumberTheory.Langlands.Search.Tile
