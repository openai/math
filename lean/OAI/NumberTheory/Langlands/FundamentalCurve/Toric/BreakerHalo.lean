module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker.BreakerMatch
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker.BreakerChain
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.BinsMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Recode
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRoof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric

/-!
# Halos for compatible coils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

lemma Dial.slide_pair (d : Dial T G U W) (F : BS W) (p : Leaf T A X) (t v : A → G) (r) :
    (d.slide F p t).call (d.slide F p v) r = d.pitch F p (fun x => v x / t x) r := by
  have e : d.lever p (fun x => v x / t x) ≫ᵢ d.lever p t = d.lever p v := by
    rw [← d.lever_mul]
    simp
  unfold Dial.slide Dial.pitch Dial.tug
  rw [← e, mv_seq, call_mv]

namespace Breaker.Fit

variable {r : Shoal} {b L : ℝ} {d m k : ℕ} {l : Pen}
variable {i : Ink T} [i.Good]

lemma beat (h : Fit r b 1 m k 1 l) (w : Weather i m l)
    (u : Inlet H k) (a : u.I) {n} (hm : m ≤ n) (hn : n < k) :
    Halo r (fun z (_ : Fin 1) => u.pos a (Loop.inc hn z)) (fun z => (u.coil m l).beat i z a) := by
  simp_rw [u.beat_eq l i a hm hn]
  refine h.toBudget.halo (k := k)
    (fun x y e => Loop.inc_inj hn ((u.orient a).sep (e 0))) ?_
    (fun z => (i.clean_scan ..).mean) ?_
  · intro z; rw [← w.cap]; exact i.capped_scan ..
  intro j hj x y dist
  let p := (u.orient a).sub hn
  have hb := (musicBits_le m).trans hm
  refine h.match_scan w _ _ _ (p.fair_bit hb x) (p.fair_bit hb y) j hj
    ((p.bit_mismatch hb x y).trans ?_)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (dist 0) (by positivity)

variable (h : Fit r b d m k L l) (w : Weather i m l)
variable {u : Inlet H k} {a : u.I} (hm : m ≤ k) (q : Leaf T A X)
include h w hm

private lemma pulse {j} (hj : j ≤ k) (t v : A → Loop k)
    (dist : ∀ x, dist (u.pos a (t x)) (u.pos a (v x)) ≤ L * span r j) :
    (drumLoop T k).pitch ((u.coil m l).sound i k a) q (fun x => v x / t x) (strike b j)
      ≤ cost b j := by
  have := q.fin
  have := q.ne
  let p := u.orient a
  have hb := (musicBits_le m).trans hm
  have fair := (p.fair_bin hb).comp (Fair.snd (A := A))
  rw [u.sound_end l i a hm, Dial.pitch, Dial.tug, i.zero_tensor_scan q, Dial.lever,
    show (drumLoop T k).leaf = stampLoop T k from rfl, i.mv_scan]
  refine h.match_scan w _ _ _ fair (fair.comp (Fair.equiv _)) j hj (mismatch_slice _ _ ?_)
  intro x
  change mismatch _ (fun z => p.bin (musicBits m) (z * (v x / t x)⁻¹)) ≤ _
  rw [inv_div,mismatch_comm]
  have e := p.bin_mismatch hb (t x / v x) 1
  simp only [mul_one, p.dist_eq, div_one] at e
  refine e.trans ?_
  rw [← p.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist x) (by positivity)

lemma slide {v : Leaf T B Y} {F ε}
    (keep : (drumLoop T k).Kept ((u.coil m l).sound i k a) v F ε)
    {J : Type} (pos : J → Fin d → ℂ) (sep : Spaced pos k) (t : J → A → Loop k)
    (lip : ∀ z z' x D, 0 ≤ D → (∀ q', dist (pos z q') (pos z' q') ≤ D) →
      dist (u.pos a (t z x)) (u.pos a (t z' x)) ≤ L * D) :
    Halo r pos (fun z => ((drumLoop T k).pad v).slide F q (t z)) := by
  refine h.toBudget.halo sep (fun _ => keep.signal.cap.zero_tensor.mv _) ?_ ?_
  · simp [Dial.slide,Dial.tug,mean_tensor,keep.signal.mean]
  intro j hj z z' dist
  rw [Dial.slide_pair]
  exact (keep.pitch ..).trans (h.pulse w hm q hj _ _
    (fun x => lip z z' x _ (by unfold span; positivity) dist))

end Breaker.Fit
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
