module

public import OAI.NumberTheory.Langlands.Hide
public import OAI.NumberTheory.Langlands.PagesOverlap
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Bodies on pages

Cost bounds for sum and meet, and a precise pairing bound with an exact (subgroup)
reading, using the two-chain page interface.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {W ι : Type} [AddCommGroup W]

namespace Page

variable (p : Page W ι) (s t : Set ι) (A B : Body W)

theorem diff_read_inter_le :
    (p.read (s ∩ t)).diff ≤ (p.read s).diff + (p.read t).diff := by
  rintro _ ⟨x, z, h, rfl⟩
  obtain ⟨y, h₁, h₂⟩ : z ∈ (p.read s).reach (p.read t) x := by rw [reach_read]; exact h
  exact ⟨_, Reading.sub_mem_diff _ h₁, _, Reading.sub_mem_diff _ h₂, sub_add_sub_cancel ..⟩

variable [Finite W] [Fintype ι]

theorem hideCost_inter_union_le :
    (p.read (s ∩ t)).hideCost (A+B) + (p.read (s ∪ t)).hideCost (A.meet B) ≤
      26 * ((p.read s).hideCost A + (p.read t).hideCost B) := by
  have hl : (p.read (s ∪ t)).diff ≤ (p.read s).diff :=
    Reading.diff_antitone (p.read_mono Set.subset_union_left)
  have hr : (p.read (s ∪ t)).diff ≤ (p.read t).diff :=
    Reading.diff_antitone (p.read_mono Set.subset_union_right)
  have hj := (Body.drift_mono (p.diff_read_inter_le s t) (A+B)).trans (Body.add_drift_add_le ..)
  rw [Reading.hideCost_eq, Reading.hideCost_eq]
  linarith only [hj, Body.drift_meet_le (p.read (s ∪ t)).diff A B, Body.drift_mono hl A,
    Body.drift_mono hr B, hidden_inter_union p s t, Body.vol_add_meet_upper A B,
    (p.read s).err_le_hideCost A, (p.read t).err_le_hideCost B,
    (p.read s).drift_le_hideCost A, (p.read t).drift_le_hideCost B,
    (p.read s).hideCost_eq A, (p.read t).hideCost_eq B,
    (p.read s).hideCost_nonneg A, (p.read t).hideCost_nonneg B]

theorem hideCost_inter_le :
    (p.read (s ∩ t)).hideCost (A+B) ≤
      26 * ((p.read s).hideCost A + (p.read t).hideCost B) :=
  (le_add_of_nonneg_right (Reading.hideCost_nonneg ..)).trans (hideCost_inter_union_le ..)

theorem hideCost_union_le :
    (p.read (s ∪ t)).hideCost (A.meet B) ≤
      26 * ((p.read s).hideCost A + (p.read t).hideCost B) :=
  (le_add_of_nonneg_left (Reading.hideCost_nonneg ..)).trans (hideCost_inter_union_le ..)

theorem abs_traffic_sub_drift_le :
    |(p.read s).traffic (p.read t) - A.drift B| ≤
      27 * ((p.read s).hideCost A + (p.read t).hideCost B) := by
  rw [traffic_read, Body.drift, sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (Reading.abs_hidden_sub_le ..)
    (Reading.abs_hidden_sub_le ..)).trans ?_)
  linarith only [hideCost_inter_le p s t A B, (p.read s).hideCost_nonneg A]

end Page

/-- Absolute constant for the following bounds. -/
def hideConst : ℝ := 10000000 * packConst 2

theorem hideConst_pos : 0 < hideConst :=
  mul_pos (by norm_num) (packConst_pos _)

namespace Book.Sparse

open Combinatorics.Langlands

variable {X : Type*} [MetricSpace X] [Zero X] [Finite W]
    {b : Book W X} (h : b.Sparse) (hp : TwoChainPages)
    {D : ℝ} (hd : digitLoss W ≤ D)

/-- Bound on changing an input reading to one produced by packing. -/
private theorem change_le {r s : Reading W} {A : Body W} (hd : digitLoss W ≤ D)
    (h : b.Sparse)
    (hr : r.hideCost A ≤ D) (hs : s.hideCost A ≤ 52 * (packConst 2 * D)) :
    dist (b r.point) (b s.point) ^ 2 ≤ 10800 * (b.rate * (packConst 2 * D)) := by
  have hd₁ := (one_le_digitLoss _).trans hd
  have hd₂ := le_mul_of_one_le_left (zero_le_one.trans hd₁) (one_le_packConst 2)
  calc
    _ ≤ 200 * b.rate * (1 + (r.hideCost A + s.hideCost A)) := h.dist_sq_hide ..
    _ ≤ 200 * b.rate * (54 * (packConst 2 * D)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd₁, hd₂, hr, hs])
        (mul_nonneg (by norm_num) b.rate_nonneg)
    _ = _ := by ring

include h hp hd

/-- Precise pairing with an exact negative (subgroup) reading. -/
theorem pairing_hide [CAT0Cone X] (H : AddSubgroup W) {B : Body W} {r : Reading W}
    (hr : r.hideCost B ≤ D) :
    |pairing (b (Reading.coset H).negPoint) (b r.point) + b.rate * (Body.subgroup H).drift B| ≤
      b.rate * (hideConst * D + Real.sqrt (hideConst * D * (Body.subgroup H).vol)) := by
  let A := Body.subgroup H
  have hd₀ := zero_le_one.trans ((one_le_digitLoss _).trans hd)
  have hn := mul_nonneg (packConst_pos 2).le hd₀
  have ha : A.err ≤ D := by rw [Body.err_subgroup]; exact hd₀
  have hb := (r.err_le_hideCost B).trans hr
  obtain ⟨ι, _, p, v, _, _, _, hA, hB, he⟩ := hp.pair A B hd ha hb
  let x := b (Reading.coset H).negPoint
  let y := b r.point
  let y' := b (p.read (v B)).point
  have hx : dist x 0 ^ 2 = b.rate * A.vol := by
    unfold x
    rw [ b.dist_zero_sq, Reading.energy_negPoint', Reading.hidden_coset]
  have hm : dist y y' ^ 2 ≤ b.rate * (hideConst * D) := by
    refine (change_le hd h hr (hB.trans (by linarith only [hn]))).trans ?_
    unfold hideConst
    linarith only [mul_nonneg b.rate_nonneg hn]
  have h₁ : |pairing x y - pairing x y'| ≤ b.rate * Real.sqrt (hideConst * D * A.vol) := by
    rw [pairing_comm x y, pairing_comm x y']
    refine (abs_pairing_sub_le ..).trans ?_
    rw [← Real.sqrt_sq b.rate_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans ?_
    rw [hx]
    exact le_of_eq (by ring)
  have h₂ : |pairing x y' + b.rate * A.drift B| ≤ b.rate * (hideConst * D) := by
    unfold x y'
    rw [← he H rfl, b.pairing_negPoint_read, ← mul_neg, ← mul_add, neg_add_eq_sub,
      abs_mul, abs_of_nonneg b.rate_nonneg, abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ b.rate_nonneg
    refine (p.abs_traffic_sub_drift_le _ _ A B).trans ?_
    unfold hideConst
    linarith only [hA, hB, hn]
  change |pairing x y + b.rate * A.drift B| ≤ b.rate * (_ + Real.sqrt (_ * A.vol))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1],
    by linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2]⟩

omit h hp hd in
private theorem tri_sq {a b c : ℝ} (h : |a| ≤ |b| + |c|) : a^2 ≤ 2 * (b^2 + c^2) := by
  rw [← sq_abs a, ← sq_abs b, ← sq_abs c]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (|b| - |c|)]

variable {A B : Body W} {r s : Reading W}

/-- The square root of the body gap approximates the distance. -/
theorem dist_hide (hr : r.hideCost A ≤ D) (hs : s.hideCost B ≤ D) :
    (dist (b r.point) (b s.point) - Real.sqrt (b.rate * A.gap B)) ^ 2 ≤
      b.rate * (hideConst * D) := by
  obtain ⟨ι, _, p, v, _, _, _, hA, hB, _⟩ := hp.pair A B hd
    ((r.err_le_hideCost A).trans hr) ((s.err_le_hideCost B).trans hs)
  have hd₀ := zero_le_one.trans ((one_le_digitLoss _).trans hd)
  have hn := mul_nonneg (packConst_pos 2).le hd₀
  let x := b (p.read (v A)).point
  let y := b (p.read (v B)).point
  let L := b.rate * (packConst 2 * D)
  have hgap : |dist x y ^ 2 - b.rate * A.gap B| ≤ b.rate * (108 * (packConst 2 * D)) := by
    unfold x y
    rw [dist_sq_read, ← mul_sub, abs_mul, abs_of_nonneg b.rate_nonneg]
    apply mul_le_mul_of_nonneg_left _ b.rate_nonneg
    rw [Reading.toll, Body.gap, add_sub_add_comm]
    refine (abs_add_le ..).trans ((add_le_add (p.abs_traffic_sub_drift_le ..)
      (p.abs_traffic_sub_drift_le ..)).trans ?_)
    linarith only [hA, hB]
  let q := Real.sqrt (b.rate * A.gap B)
  have hq : q ^ 2 = b.rate * A.gap B :=
    Real.sq_sqrt (mul_nonneg b.rate_nonneg (Body.gap_nonneg ..))
  have he : (dist x y - q)^2 ≤ 108 * L := by
    rw [← hq] at hgap
    have hg : |dist x y ^ 2 - q ^ 2| ≤ 108 * L :=
      hgap.trans_eq (by unfold L; ring)
    rcases le_total (dist x y) q with h|h
    · linarith only [(abs_le.mp hg).1,
        mul_nonneg (sub_nonneg.mpr h) (dist_nonneg (x:=x) (y:=y))]
    · linarith only [(abs_le.mp hg).2, mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ q from Real.sqrt_nonneg _)]
  have hm : (dist (b r.point) (b s.point) - dist x y)^2 ≤ 43200 * L := by
    apply le_trans (b := 2 * (dist (b r.point) x ^ 2 + dist (b s.point) y ^ 2))
    · apply tri_sq
      simp only [abs_of_nonneg dist_nonneg]
      refine (abs_sub_le _ (dist x (b s.point)) _).trans
        (add_le_add (abs_dist_sub_le ..) ?_)
      rw [dist_comm x, dist_comm x]; exact abs_dist_sub_le ..
    · have h₁ : dist (b r.point) x ^ 2 ≤ 10800 * L :=
        change_le hd h hr (hA.trans (by linarith only [hn]))
      have h₂ : dist (b s.point) y ^ 2 ≤ 10800 * L :=
        change_le hd h hs (hB.trans (by linarith only [hn]))
      linarith only [h₁, h₂]
  refine (tri_sq (abs_sub_le _ (dist x y) q)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hm he) (by norm_num)).trans ?_
  unfold L hideConst
  linarith only [mul_nonneg b.rate_nonneg hn]

/-- Changing to join and meet approximately preserves cone sum. -/
theorem coneAdd_hide [CAT0Cone X] (hr : r.hideCost A ≤ D) (hs : s.hideCost B ≤ D)
    {j m : Reading W} (hj : j.hideCost (A+B) ≤ D) (hm : m.hideCost (A.meet B) ≤ D) :
    dist (coneAdd (b r.point) (b s.point)) (coneAdd (b j.point) (b m.point)) ^ 2 ≤
      b.rate * (hideConst * D) := by
  obtain ⟨ι, _, p, v, _, _, _, hA, hB, _⟩ := hp.pair A B hd
    ((r.err_le_hideCost A).trans hr) ((s.err_le_hideCost B).trans hs)
  have hd₀ := zero_le_one.trans ((one_le_digitLoss _).trans hd)
  have hn := mul_nonneg (packConst_pos 2).le hd₀
  let L := b.rate * (packConst 2 * D)
  have aux {r s r' s' : Reading W} {A B : Body W}
      (h₁ : r.hideCost A ≤ D) (h₂ : s.hideCost B ≤ D)
      (h₃ : r'.hideCost A ≤ 52 * (packConst 2 * D))
      (h₄ : s'.hideCost B ≤ 52 * (packConst 2 * D)) :
      dist (coneAdd (b r.point) (b s.point)) (coneAdd (b r'.point) (b s'.point)) ^ 2
        ≤ 43200 * L := by
    refine (tri_sq (b := dist (b r.point) (b r'.point))
      (c := dist (b s.point) (b s'.point)) ?_).trans ?_
    · simp only [abs_of_nonneg dist_nonneg]; exact dist_coneAdd_le ..
    · unfold L
      linarith only [change_le hd h h₁ h₃, change_le hd h h₂ h₄]
  have h₁ := aux hr hs (hA.trans (by linarith only [hn])) (hB.trans (by linarith only [hn]))
  have h₂ := aux hj hm ((p.hideCost_inter_le (v A) (v B) A B).trans (by linarith only [hA, hB]))
    ((p.hideCost_union_le (v A) (v B) A B).trans (by linarith only [hA, hB]))
  rw [coneAdd_read] at h₁
  rw [dist_comm] at h₂
  refine (tri_sq ?_).trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num)).trans ?_)
  · simp only [abs_of_nonneg dist_nonneg]; exact dist_triangle ..
  · unfold L hideConst
    linarith only [mul_nonneg b.rate_nonneg hn]

end Book.Sparse
end OAI.NumberTheory.Langlands
