module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence

/-!
# Recovering colength by short rays

A variant of assembly:pressure directly in BL or any BT lattice,
using continuous steps. It allows aggregate control even for
mask-dependent intermediate tests selected after the partition.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {A : Type*} [GeneralizedBooleanAlgebra A]
  {M : Λ} {L : A → ℝ → ℝ → Λ} {μ : A → ℝ} {b : Law}
  {i j t r x w : ℝ}

variable (h : View M L μ b)
include h

theorem View.tiny_clip (hi : b.ok i) (hj : b.ok j) (hij : i < j)
    (hr : r < b.B i) (ht : 0 < t) :
    ∀ᶠ a in Mask.tiny, (j-i)*t * (μ a * r) ≤ clip M (L a j t) ((j-i)*t) := by
  have hl : (j-i)*t*r < t * (b.area j - b.area i) := by
    rw [mul_comm _ t,mul_assoc]
    exact mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_left hr (sub_pos.mpr hij)).trans_le
      (b.area_lower hi hj hij.le)) ht
  filter_upwards [Mask.eventually_lit.mp
    ((h.sec hi hj hij.le ht.le).eventually (lt_mem_nhds hl))]
      with a ha
  rcases (h.nonneg a).eq_or_lt with he | he
  · rw [← he,zero_mul,mul_zero]
    exact clip_nonneg ..
  rw [mul_left_comm, ← le_div_iff₀' he]
  exact (ha he).le

omit h in
lemma slack {m b r : ℝ} (hr : r < m*b) : ∃ r' < b, r < m*r' := by
  have he : Tendsto (fun r' : ℝ => m*r') (𝓝[<] b) (𝓝 (m*b)) :=
    continuousWithinAt_const.mul continuousWithinAt_id
  have hlt : ∀ᶠ r' in 𝓝[<] b, r' < b := self_mem_nhdsWithin
  exact (hlt.and (he.eventually (lt_mem_nhds hr))).exists

theorem View.rich_clip (Ω : A) (hj : b.ok j) (hjp : 0 < j)
    (ht : 0 < t) (hr : r < μ Ω * b.B j) :
    ∃ k c : ℝ, 0 < c ∧ c < k ∧ k < j ∧
      ∀ᶠ p : Finpartition Ω in atBot,
        r < (∑ a ∈ p.parts, clip M (L a k t) (c*t)) / (c*t) := by
  obtain ⟨r',hr',hr⟩ := slack hr
  obtain ⟨i,hi,hij,hr'⟩ := b.approach hj hjp hr'
  obtain ⟨k,hik,hkj⟩ := exists_between hij
  have ok : b.ok k := ⟨(hi.trans hik).le,hkj.le.trans hj.2⟩
  have hc := sub_pos.mpr hik
  refine ⟨k,k-i,hc,sub_lt_self k hi,hkj,?_⟩
  have he := h.tiny_clip ⟨hi.le,hij.le.trans hj.2⟩ ok hik hr' ht
  filter_upwards [(Mask.eventually_bits Ω).mp (Mask.eventually_tiny.mp he Ω)]
    with p hp
  apply hr.trans_le
  rw [le_div_iff₀' (mul_pos hc ht), ← h.mass.sum_parts p, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum hp

theorem View.ray (hj : b.ok j) (ht : 0 < t) (hr : r < b.B j) (hx : 0 ≤ x) :
    ∀ᶠ a in Mask.tiny, ∀ Y, M ⊓ shift Y x ≤ L a j t →
      μ a * (x*r) ≤ gap M Y := by
  rcases hj.1.eq_or_lt with rfl | hjp
  · rw [b.zero] at hr
    exact Eventually.of_forall fun a _ _ =>
      (mul_nonpos_of_nonneg_of_nonpos (h.nonneg a)
        (mul_nonpos_of_nonneg_of_nonpos hx hr.le)).trans (gap_nonneg ..)
  obtain ⟨i,hi,hij,hri⟩ := b.approach hj hjp hr
  filter_upwards [h.tiny_clip ⟨hi.le,hij.le.trans hj.2⟩ hj hij hri ht]
    with a ha Y hy
  rw [mul_left_comm]
  exact (clip_slope Y hx (mul_pos (sub_pos.mpr hij) ht)
    (ha.trans (clip_anti_right hy _ _))).trans (clip_le ..)

/-- Let x = w−jt in `ray`. Available as close to w as required. -/
theorem View.short_ray (hj : b.ok j) (hw : 0 < w) (hr : r < w * b.B j) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ j*t ≤ w ∧
      ∀ᶠ a in Mask.tiny, ∀ Y, M ⊓ shift Y (w-j*t) ≤ L a j t →
        μ a * r ≤ gap M Y := by
  obtain ⟨r',hr',hr⟩ := slack hr
  have hc : Tendsto (fun t => w-j*t) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    have hf : Continuous (fun t => w-j*t) := by fun_prop
    simpa [ContinuousWithinAt] using hf.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [he,hc.eventually (lt_mem_nhds hw),
    (hc.mul_const r').eventually (lt_mem_nhds hr)]
      with t ht hx hr
  refine ⟨ht,sub_nonneg.mp hx.le, (h.ray hj ht hr' hx.le).mono fun a ha Y hy =>
    (mul_le_mul_of_nonneg_left hr.le (h.nonneg a)).trans (ha Y hy)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
