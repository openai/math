module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Weather
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large

/-!
# Dyadic price comparison

Deterministic comparison from a plateau index. A simplification of
chamber:L8: only compare prices for ages related by a power of two.
We now use *stretched* fair plateaux to compare even absolute price
(after doubling a large number of times the gap is exponentially small).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

variable {s : Scale}

theorem Scale.Guarded.le {b a : Arc} (hb : s.Guarded b a) (h : s.Large) : b ≤ a :=
  ⟨by linarith [hb.left, one_div_pos.mpr h.pos],
    by linarith [hb.right, one_div_pos.mpr h.pos]⟩

namespace Scale.Large
variable (h : s.Large)
include h

lemma Q_pos (j) : 0 < s.Q j := mul_pos h.pos (octave_pos j)

lemma oct_le_Q {j} (hj : s.m ≤ j) : octave s.m ≤ s.Q j :=
  le_trans (octave_mono hj) (le_mul_of_one_le_left (octave_pos _).le h.one)

lemma winter_pos : 0 < s.winterError := one_div_pos.mpr (pow_pos h.pos _)

lemma winter_le : s.winterError ≤ 1/s.M^2 :=
  one_div_le_one_div_of_le (pow_pos h.pos _) (h.pow_mono (by decide))

end Scale.Large

namespace Weather.Valid
variable {w : Weather} (hw : w.Valid s) (h : s.Large)
include hw h


omit h in
lemma defect_floor {b} (hb : b ≤ w.root) (hlen : 1/s.M ≤ b.len) (i)
    {x} (hx : octave s.m ≤ x) :
    s.winterError ≤ w.defect s b i x := by
  unfold defect
  linarith only [hw.lower hb hlen i hx]

lemma defect_nonneg {b} (hb : b ≤ w.root) (hlen : 1/s.M ≤ b.len) (i)
    {x} (hx : octave s.m ≤ x) : 0 ≤ w.defect s b i x :=
  le_trans (by linarith [h.winter_pos]) (hw.defect_floor hb hlen i hx)

lemma step {b} (hb : b ≤ w.root) (hlen : 1/s.M ≤ b.len) (i)
    {x} (hx : octave s.m ≤ x) :
    |w.price b i (2*x) - w.price b i x| ≤ w.defect s b i x := by
  have hl := hw.lower hb hlen i hx
  unfold delta at hl
  unfold defect delta
  rw [abs_le]
  constructor <;> linarith only [hl,h.winter_pos]

lemma defect_weight {b} (hb : b ≤ w.root) (hlen : 1/s.M ≤ b.len) (i j)
    {x y} (hx : octave s.m ≤ x) (hxy : x ≤ y)
    (ha : x + max (w.overhead b i) (w.overhead b j) ≤ y) :
    x * w.defect s b i x ≤ 2 * y * w.defect s b j y := by
  have hn := (hw.nested hb hlen i j hx hxy ha).1
  have hy := hx.trans hxy

  have ht := mul_le_mul_of_nonneg_left (hw.defect_floor hb hlen j hy)
    ((octave_pos s.m).le.trans hy)
  unfold defect at ht ⊢
  linarith only [ht, hn, mul_le_mul_of_nonneg_right hxy h.winter_pos.le]

omit h hw in
private lemma up_oct (k : ℕ) : 1 ≤ octave k :=
  octave_zero ▸ octave_mono (Nat.zero_le k)

lemma risk_nonneg {j} (hj : s.m ≤ j) :
    0 ≤ w.risk s j :=
  Finset.sum_nonneg fun _ _ =>
    hw.defect_nonneg h le_rfl hw.width _ (h.oct_le_Q (hj.trans (Nat.le_add_right ..)))

variable {j : ℕ} (hj : w.Fair s j) {b : Arc} (hb : s.Guarded b w.root)
include hj hb

lemma chain (i : ℤ) {n : ℕ} (hn : n ≤ 2*s.m)
    {x} (hx : octave s.m ≤ x) (hx' : x ≤ s.Q j)
    (head : x + max (w.overhead b i) (w.overhead b 0) ≤ s.Q j) :
    x * b.len * |w.price b i x - w.price b i (octave n * x)| ≤
      2 * s.Q j * (8 / s.M^2) := by
  let f (k : ℕ) := w.price b i (octave k * x)
  let g (k : ℕ) := w.defect s w.root 0 (s.Q (j+k))
  have h0 := ((octave_pos s.m).trans_le hx).le
  have hq k : octave k * x ≤ s.Q (j+k) := by
    unfold Scale.Q at *
    rw [octave_add, ← mul_assoc, mul_comm _ (octave k)]
    exact mul_le_mul_of_nonneg_left hx' (octave_pos k).le
  have hxk k := hx.trans (le_mul_of_one_le_left h0 (up_oct k))
  have pos k : 0 ≤ g k := hw.defect_nonneg h le_rfl hw.width _ ((hxk k).trans (hq k))

  have step' (k) : x * b.len * |f (k+1) - f k| ≤ 2 * s.Q j * g k := by
    let y := octave k * x
    have y0 := mul_nonneg (octave_pos k).le h0
    have eqn : s.Q (j+k) = octave k * s.Q j := by unfold Scale.Q; rw [octave_add]; ring
    have cross : y + max (w.overhead b i) (w.overhead b 0) ≤ s.Q (j+k) := by
      rw [eqn]; unfold y
      linarith only [head, le_mul_of_one_le_left (sub_nonneg.mpr hx') (up_oct k)]
    apply le_of_mul_le_mul_left _ (octave_pos k)
    calc
      _ = b.len * (y * |w.price b i (2*y) - w.price b i y|) := by
        unfold f y; rw [octave_succ, mul_assoc 2]; ring
      _ ≤ b.len * (y * w.defect s b i y) := by
        apply mul_le_mul_of_nonneg_left _ b.len_pos.le
        exact mul_le_mul_of_nonneg_left (hw.step h (hb.le h) hb.long _ (hxk k)) y0
      _ ≤ b.len * (2 * s.Q (j+k) * w.defect s b 0 (s.Q (j+k))) :=
        mul_le_mul_of_nonneg_left
          (hw.defect_weight h (hb.le h) hb.long _ _ (hxk k) (hq k) cross) b.len_pos.le
      _ ≤ 2 * s.Q (j+k) * (w.root.len * g k) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hw.subarc hb ((hxk k).trans (hq k)))
          (by have := h.Q_pos (j+k); positivity)
      _ ≤ 2 * s.Q (j+k) * g k :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pos k)
          (w.root.len_le.trans (by unfold bandwidth; norm_num)))
          (by have := h.Q_pos (j+k); positivity)
      _ = _ := by rw [eqn]; ring
  calc
    _ = x * b.len * |∑ k ∈ Finset.range n, (f (k+1) - f k)| := by
      rw [Finset.sum_range_sub, abs_sub_comm]
      simp only [f, octave_zero, one_mul]
    _ ≤ x * b.len * ∑ k ∈ Finset.range n, |f (k+1) - f k| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (mul_nonneg h0 b.len_pos.le)
    _ ≤ 2 * s.Q j * ∑ k ∈ Finset.range n, g k := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => step' k)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun k _ _ => pos k)).trans hj)
      (by have := h.Q_pos j; positivity)

theorem compare (i k : ℤ) {x y W}
    (hW : 0 ≤ W) (hW' : W ≤ s.Q j / 2) (hyW : W ≤ s.M * y)
    (hr : w.overhead b 0 ≤ W)
    (hi : w.overhead b i ≤ W) (hk : w.overhead b k ≤ W)
    (hd : ∃ n ≤ s.m, y = octave n * x)
    (hx : octave s.m ≤ x) (hy : y ≤ s.Q j / 2) :
    |w.price b i x - w.price b k y| ≤
      (4 * s.Q j * (8 / s.M^2)) / (x * b.len) + 2 / s.M := by
  have Qp := h.Q_pos j
  have xp := (octave_pos _).trans_le hx
  obtain ⟨a,ha',ha⟩ := hd
  have xy : x ≤ y := ha ▸ le_mul_of_one_le_left xp.le (up_oct a)
  let z := octave s.m * y
  have yz : y ≤ z := le_mul_of_one_le_left (xp.le.trans xy) (up_oct _)
  have xz : z = octave (s.m+a) * x := by unfold z; rw [ha, octave_add, mul_assoc]

  have relay (l) (hl : w.overhead b l ≤ W) {m : ℕ} (hm : m ≤ 2*s.m) (u : ℝ)
      (xu : x ≤ u) (uy : u ≤ y) (uz : z = octave m * u) :
      |w.price b l u - w.price b 0 (z+W)| ≤ (2*s.Q j*(8/s.M^2))/(x*b.len) + 1/s.M := by
    apply le_trans (abs_sub_le _ (w.price b l z) _)
    apply add_le_add
    · rw [le_div_iff₀ (mul_pos xp b.len_pos), mul_comm, uz]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right xu b.len_pos.le)
        (abs_nonneg _))
      exact hw.chain h hj hb l hm (hx.trans xu) (by linarith only [uy,hy,Qp])
        (by linarith only [uy,hy,max_le hl hr,hW'])
    · apply (hw.nested (hb.le h) hb.long l 0 (hx.trans (xy.trans yz))
        (le_add_of_nonneg_right hW) (add_le_add le_rfl (max_le hl hr))).2
      rw [add_sub_cancel_left]; unfold z
      linarith only [mul_le_mul_of_nonneg_right hyW (octave_pos s.m).le]
  have hk' := relay k hk (show s.m ≤ 2*s.m by omega) y xy le_rfl rfl
  rw [abs_sub_comm] at hk'
  apply le_trans (abs_sub_le _ (w.price b 0 (z+W)) _)
  apply le_trans (add_le_add (relay i hi (by omega) x le_rfl xy xz) hk')
  exact le_of_eq (by ring)

end Weather.Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
