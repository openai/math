module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pack
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples

/-!
# Reverse packing

To show there is enough payment above a probe slot.
See the full-strength result `Probe.Valid.reverse_pack`.

Take many small low slots, short and thin relative to the probe. They
fit into the high slot along a reverse lens. For each low slot, use a
long interval (relative to probe bandwidth) of prime shifts where it
fits; summed aperture then reaches arbitrarily close to the full probe
beta scale.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
namespace Probe
variable {L : ℝ} {U : Set Nat.Primes} {q : Probe L}

theorem Valid.aperture_reverse (v : q.Valid)
    {i : Index} {B : Box L} {p : Nat.Primes}
    (h : shifted p 1 B.band ≤ (q.high i).band)
    (ha : B.age ≤ (q.high i).age) :
    scale i * (((q.high i).age - B.age) * weightP p) ≤
      aperture p 1 B (q.high i).age := by
  have hp := logPrime_pos p
  have hle := h.1
  rw [v.lo_high] at hle
  have h₁ : scale i * Real.exp (-logPrime p) ≤ B.band.lower := by
    rw [scale, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← sub_eq_add_neg, sub_le_iff_le_add]
    simpa only [shifted, FBand.shift_lo, Int.cast_one, one_mul] using hle
  have h₂ : B.band.lower ≤ (shifted p 1 B.band).lower := by
    apply Real.exp_le_exp.mpr
    simp only [shifted, FBand.shift_lo, Int.cast_one, one_mul]
    exact le_add_of_nonneg_right hp.le
  rw [aperture, min_eq_left h₂, weightP_eq]
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha)) hp.le)

private theorem fill_depth {α} (s : Finset α) (D : α → ℝ) (h : ∀ i, 0 < D i)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ ∑ i ∈ s, D i) :
    ∃ f : α → ℝ, (∑ i ∈ s, f i) = r ∧ ∀ i, 0 < f i ∧ f i ≤ D i := by
  have hp := hr.trans_le hle
  refine ⟨fun i => (r / ∑ j ∈ s, D j) * D i, ?_, fun i =>
    ⟨mul_pos (div_pos hr hp) (h i), mul_le_of_le_one_left (h i).le ((div_le_one hp).mpr hle)⟩⟩
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hp.ne']

theorem Valid.reverse (v : q.Valid) (hU : Horizon U)
    {k : ℕ} {B : Box L} (ha : B.age < (q.ref k).age)
    (hb : B.band.len < (q.ref k).band.len)
    {z : ℝ} (hz : 0 < z)
    (hz' : z * (q.ref k).mass <
      ((q.ref k).age - B.age) * ((q.ref k).band.len - B.band.len)) :
    ∀ᶠ n in atTop, ∃ (s : Finset Nat.Primes) (D : Nat.Primes → ℝ),
      (∑ p ∈ s, D p) = z * q.beta (k,n) ∧
      ∀ p ∈ s, p ∈ U ∧ Lens p 1 B (q.high (k,n)) (D p) := by
  let a := (q.ref k).band.lo - B.band.lo
  let b := (q.ref k).band.hi - B.band.hi
  have hl : (q.ref k).band.len - B.band.len = b - a := by
    unfold FBand.len b a; ring
  have hab : a < b := sub_pos.mp (hl ▸ sub_pos.mpr hb)
  rw [hl] at hz'
  have e := ((hU a b hab).const_mul _).eventually (lt_mem_nhds hz')
  refine e.mono fun n hn => ?_
  let s := primesIn U a b n
  let D := fun p => scale (k,n) * (((q.ref k).age - B.age) * weightP p)
  have hp (p) : 0 < D p :=
    mul_pos (scale_pos _) (mul_pos (sub_pos.mpr ha) (weightP_pos _))
  have ht : z * q.beta (k,n) ≤ ∑ p ∈ s, D p := by
    simp only [D, ← Finset.mul_sum]
    rw [Probe.beta, mass_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hn.le (scale_pos _).le
  obtain ⟨f,hf,hfp⟩ := fill_depth s D hp (mul_pos hz (q.beta_pos _)) ht
  refine ⟨s,f,hf,fun p h => ?_⟩
  obtain ⟨hm,h₁,h₂⟩ := (mem_primesIn ..).mp h
  have hle : shifted p 1 B.band ≤ (q.high (k,n)).band := by
    simp only [shifted, high, Box.shift_band, FBand.le_iff, FBand.shift_lo, FBand.shift_hi,
      Int.cast_one, one_mul]
    dsimp only [a,b] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  exact ⟨hm, hle, ha, (hfp p).1, (hfp p).2.trans (v.aperture_reverse hle ha.le)⟩

private theorem pack_small {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (hc' : c < 1)
    (H : Box L) (hm : H.mass < d) :
    ∃ s : Finset (Box L), Family d s ∧ (∑ A ∈ s, A.mass) = d ∧
      s.card * H.mass ≤ d / c^2 + d ∧
      ∀ A ∈ s, A.mass < d ∧ A.age ≤ c * H.age ∧ A.band.len ≤ c * H.band.len := by
  -- Fit N slots of mass d/N such that d/N ≤ c²·(probe mass).
  have hc2 : 0 < c^2 := sq_pos_of_pos hc
  have hp := mul_pos hc2 H.mass_pos
  let n := ⌈d / (c^2 * H.mass)⌉₊
  have hceil : d / (c^2 * H.mass) ≤ n := Nat.le_ceil _
  have hn : (0 : ℝ) < n := (div_pos hd hp).trans_le hceil
  have hsmall : d / n ≤ c^2 * H.mass := by
    rw [div_le_iff₀ hn, mul_comm]
    exact (div_le_iff₀ hp).mp hceil
  have hlt : d / n < d :=
    hsmall.trans_lt <| (mul_le_of_le_one_left H.mass_pos.le
      (pow_le_one₀ hc.le hc'.le)).trans_lt hm
  -- A slot that small can be at most fraction c in both dimensions.
  have hl := H.band.len_pos
  have hl' := mul_pos hc hl
  let I : FBand L :=
    ⟨0, c * H.band.len, hl', by
      rw [sub_zero]
      exact (mul_le_of_le_one_left hl.le hc'.le).trans H.band.len_le⟩
  let B := boxOn I (d / n) (div_pos hd hn)
  have bm : B.mass = d / n := boxOn_mass ..
  have bl : B.band.len = c * H.band.len := sub_zero _
  have ba : B.age ≤ c * H.age := by
    apply le_of_mul_le_mul_right _ B.band.len_pos
    rw [← Box.mass, bm, bl]
    exact hsmall.trans_eq (by unfold Box.mass; ring)
  have hm' : n * B.mass = d := by rw [bm, mul_div_cancel₀ _ hn.ne']
  obtain ⟨s,hs,hcard,hsum,hmem⟩ := pack B hm'.le
  refine ⟨s,hs,hsum.trans hm',?_,?_⟩
  · rw [hcard]
    calc
      (n : ℝ) * H.mass ≤ (d / (c^2 * H.mass) + 1) * H.mass :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos hd hp).le).le H.mass_pos.le
      _ ≤ _ := by
        rw [add_mul, ← div_div, div_mul_cancel₀ _ H.mass_pos.ne', one_mul]
        exact add_le_add_right hm.le _
  · intro A hA
    obtain ⟨t,rfl⟩ := hmem A hA
    rw [mass_shift, bm, Box.shift_band, FBand.shift_len]
    exact ⟨hlt,ba,bl.le⟩

/-- Reverse lens packing lemma.

Given `0 < z < 1`, eventually (outer variable k) there is a packing for the full
width, with cardinality `O(1/probe mass)`, of slots, each strictly fitting
and eventually (inner variable n) fitting into the probe aperture at an
array of primes and depths of total depth `z * beta`. -/
theorem Valid.reverse_pack (v : q.Valid) (hU : Horizon U)
    {d z : ℝ} (hd : 0 < d) (hz : 0 < z) (hz' : z < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in q.outer, ∃ s : Finset (Box L),
      Family d s ∧ (∑ A ∈ s, A.mass) = d ∧ s.card * (q.ref k).mass ≤ M ∧
      ∀ A ∈ s, A.mass < d ∧ ∀ᶠ n in atTop, ∃ (t : Finset Nat.Primes) (D : Nat.Primes → ℝ),
        (∑ p ∈ t, D p) = z * q.beta (k,n) ∧
        ∀ p ∈ t, p ∈ U ∧ Lens p 1 A (q.high (k,n)) (D p) := by
  obtain ⟨c,hc,hcz⟩ := exists_between (half_pos (sub_pos.mpr hz'))
  have hc' : c < 1 := by linarith
  have hz'' : z < (1-c)^2 := by linarith [sq_nonneg c]
  refine ⟨d / c^2 + d, add_pos (div_pos hd (sq_pos_of_pos hc)) hd, ?_⟩
  filter_upwards [v.ref_mass.eventually (gt_mem_nhds hd)] with k hk
  obtain ⟨s,hf,hs,hsize,hmem⟩ := pack_small hd hc hc' (q.ref k) hk
  refine ⟨s,hf,hs,hsize,fun A hA => ?_⟩
  obtain ⟨hm,ha,hb⟩ := hmem A hA
  have ha' := ha.trans_lt (mul_lt_of_lt_one_left (q.ref k).pos hc')
  have hb' := hb.trans_lt (mul_lt_of_lt_one_left (q.ref k).band.len_pos hc')
  refine ⟨hm, v.reverse hU ha' hb' hz ?_⟩
  refine (mul_lt_mul_of_pos_right hz'' (q.ref k).mass_pos).trans_le ?_
  have diff {x y : ℝ} (h : x ≤ c * y) : (1-c) * y ≤ y - x := by
    rw [sub_mul, one_mul]
    exact sub_le_sub_left h _
  rw [sq, Box.mass, mul_mul_mul_comm]
  exact mul_le_mul (diff ha) (diff hb)
    (mul_nonneg (sub_nonneg.mpr hc'.le) (q.ref k).band.len_pos.le) (sub_nonneg.mpr ha'.le)

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
