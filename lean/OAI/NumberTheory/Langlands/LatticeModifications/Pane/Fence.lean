module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.BT
import OAI.NumberTheory.Langlands.LatticeModifications.Convex

/-!
# Consequences of a slit fence; criteria for full pressure
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology
open scoped RankMetric

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ] {M : Λ}
  {i j t x y r m : ℝ} {b : Law}

private lemma clip_right (X : Λ) (hy : 0 ≤ y) :
    clip M X y = gap M X - gap M (shift X y) := by
  rw [clip, lower_eq_shift _ hy, gap_shift_right]

lemma clip_slope (X : Λ) (hy : 0 ≤ y) (hx : 0 < x)
    (h : x*r ≤ clip M (M ⊓ shift X y) x) : y*r ≤ clip M X y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  rw [clip_inf_self, clip_right _ hx.le, shift_shift] at h
  have hs := (concaveOn_clip M X).slope_anti_adjacent (Set.self_mem_Ici)
    (Set.mem_Ici.mpr (add_nonneg hy.le hx.le)) hy (lt_add_of_pos_right y hx)
  rw [add_sub_cancel_left, clip_zero, sub_zero, sub_zero] at hs
  apply (le_div_iff₀' hy).mp
  refine le_trans ((le_div_iff₀' hx).mpr ?_) hs
  rw [clip_right X (add_nonneg hy.le hx.le), clip_right X hy.le]
  linarith

section Reach
variable {L : ℝ → ℝ → Λ} (h : Reach M L)
include h

theorem Reach.cost_zero (ht : 0 ≤ t) : cost M L 0 t = 0 := by
  simp [cost,h.zero t ht]

theorem Reach.sec (hi : 0 ≤ i) (hij : i ≤ j) (ht : 0 ≤ t) :
    cost M L j t - cost M L i t = _root_.OAI.NumberTheory.Langlands.LatticeModifications.clip M (L j t) ((j-i)*t) := by
  rw [clip_right _ (mul_nonneg (sub_nonneg.mpr hij) ht)]
  unfold cost
  congr 1
  rw [← h.clip hi hij ht, gap, gap, ← inf_assoc, inf_idem]

theorem Reach.slope (hi : 0 ≤ i) (hij : i ≤ j) (ht : 0 ≤ t)
    (hx : 0 < x) (hc : x*r ≤ _root_.OAI.NumberTheory.Langlands.LatticeModifications.clip M (L i t) x) :
    (j-i)*t*r ≤ cost M L j t - cost M L i t := by
  rw [← h.clip hi hij ht] at hc
  rw [h.sec hi hij ht]
  exact clip_slope _ (mul_nonneg (sub_nonneg.mpr hij) ht) hx hc

variable [RankCC Λ]

theorem Reach.clip_le (hj : 0 ≤ j) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    _root_.OAI.NumberTheory.Langlands.LatticeModifications.clip M (L j t) x ≤ x * size M (slit M L j) := by
  rw [clip_eq_gap, lower_eq_shift _ hx, sup_comm, ← (h.isSlit hj).linear hx]
  exact gap_anti_right (Reach.slit_le M L j x ht) _

end Reach

section Fence
variable [RankCC Λ] {L : ℝ → ℝ → Λ} (h : Fence M L m b)
include h

theorem Fence.clip_bound (hj : b.ok j) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    clip M (L j t) x ≤ x * (m*b.B j) :=
  (h.clip_le hj.1 ht hx).trans (mul_le_mul_of_nonneg_left (h.bound hj) hx)

theorem Fence.curve (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) (ht : 0 ≤ t) :
    cost M L j t - cost M L i t ≤ m*t * (b.area j - b.area i) := by
  refine b.integrated_upper hi hj hij (mul_nonneg h.nonneg ht)
    (f := fun k => cost M L k t) ?_
  intro x y hx hy hxy
  rw [h.sec hx.1 hxy ht]
  exact (h.clip_bound hy ht (mul_nonneg (sub_nonneg.mpr hxy) ht)).trans_eq (by ring)

theorem Fence.budget (hj : b.ok j) (ht : 0 ≤ t) :
    cost M L j t ≤ m * (t * b.area j) := by
  simpa [h.cost_zero ht,mul_assoc] using h.curve b.ok_zero hj hj.1 ht

theorem Fence.null (hj : b.ok j) (ht : 0 ≤ t) (he : m = 0) :
    L j t = M :=
  le_antisymm (h.le hj.1 ht) (gap_nonpos.mp (by simpa [cost,he] using h.budget hj ht))

end Fence

variable {A : Type*} [GeneralizedBooleanAlgebra A]
  {L : A → ℝ → ℝ → Λ} {μ : A → ℝ}

section Lens
variable (h : Lens M L μ)
include h

theorem Lens.anti (hj : 0 ≤ j) (ht : 0 ≤ t) : Antitone (fun a => L a j t) :=
  fun a c hac => ((congrArg (fun d => L d j t) (sup_eq_right.mpr hac)).symm.trans
    (h.join hj ht a c)).le.trans inf_le_left

theorem Lens.clip_sum (hj : 0 ≤ j) (ht : 0 ≤ t) {a : A} (p : Finpartition a) (x : ℝ) :
    clip M (L a j t) x ≤ ∑ c ∈ p.parts, clip M (L c j t) x := by
  have aux (s : Finset A) :
      clip M (L (s.sup id) j t) x ≤ ∑ c ∈ s, clip M (L c j t) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [h.bot hj ht]
    | insert _ _ hi ih =>
      rw [Finset.sup_insert, id_eq, h.join hj ht, Finset.sum_insert hi]
      exact (clip_inf_le ((h.reach _).le hj ht) _ _).trans (add_le_add le_rfl ih)
  simpa only [p.sup_parts] using aux p.parts

/-- Arbitrarily remote checks suffice. It would also suffice to have
a bound on the *sum*, on one partition. Here we ask cellwise
on fine pieces, as suggested by the large-depth sampler. -/
theorem Lens.fenced [RankCC Λ]
    (hc : ∀ j, b.ok j → 0 < j → ∀ Ω (ε : ℝ), 0 < ε → ∀ t : ℝ, ∃ T ≥ t,
      ∀ᶠ a in Mask.bits Ω, clip M (L a j T) 1 ≤ μ a * (b.B j + ε)) :
    Fenced M L μ b := by
  refine ⟨h, fun a => ⟨h.reach a,h.nonneg a,?_⟩⟩
  intro j hj
  let := Ranked.metricSpace Λ
  have hh := (continuous_gap (α := Λ)).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=M)).prodMk_nhds ((h.reach a).slit_tendsto hj.1 1))
  refine le_of_tendsto hh ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  change gap M (L a j t ⊔ _) ≤ _
  rw [sup_comm, ← lower_eq_shift _ zero_le_one, ← clip_eq_gap]
  rcases hj.1.eq_or_lt with rfl | hjp
  · simp [(h.reach a).zero t ht,b.zero]
  have hε (ε : ℝ) (he : 0 < ε) :
      clip M (L a j t) 1 ≤ μ a * (b.B j + ε) := by
    obtain ⟨T,hT,hp⟩ := hc j hj hjp a ε he t
    obtain ⟨p,hp⟩ := ((Mask.eventually_bits a).mp hp).exists
    apply (clip_anti_right ((h.reach a).nest hj.1 ht hT) _ _).trans
    apply (h.clip_sum hj.1 (ht.trans hT) p 1).trans
    rw [← h.mass.sum_parts p, Finset.sum_mul]
    exact Finset.sum_le_sum hp
  have he : Continuous (fun ε => μ a * (b.B j + ε)) := by fun_prop
  simpa using ge_of_tendsto (he.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    (mem_of_superset self_mem_nhdsWithin (fun ε => hε ε))

end Lens

variable [RankCC Λ]

/-- Lower bounds per area at short test depths (as in ct:pressure).
No synchronizing of depths necessary, even across apertures. -/
theorem Fenced.of_short (h : Fenced M L μ b)
    (hl : ∀ j, b.ok j → 0 < j → ∀ t ε : ℝ, 0 < t → 0 < ε →
      ∀ᶠ a in Mask.lit μ, ∃ s ∈ Set.Icc (0:ℝ) t, ∃ x > 0,
        x * (μ a * (b.B j - ε)) ≤ clip M (L a j s) x) :
    View M L μ b := by
  refine ⟨h, ?_⟩
  intro j t hj ht
  rw [tendsto_order]
  refine ⟨?_, fun _ hr => Mask.lit_pos.mono fun a ha =>
    ((div_le_iff₀' ha).mpr ((h.fence a).budget hj ht)).trans_lt hr⟩
  intro r hr
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul] at hr
    exact Mask.lit_pos.mono fun _ ha => hr.trans_le (div_nonneg (gap_nonneg ..) ha.le)
  have low (i : ℝ) (hi : b.ok i) (d : ℝ) (hd : 0 < d) :
      ∀ᶠ a in Mask.lit μ, ∃ x > 0, x * (μ a * (b.B i - d)) ≤ clip M (L a i t) x := by
    rcases hi.1.eq_or_lt with rfl|hip
    · filter_upwards [Mask.lit_pos] with a ha
      use 1,zero_lt_one
      rw [one_mul,b.zero]
      exact (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)).trans (clip_nonneg ..)
    filter_upwards [hl i hi hip t d ht hd] with a ha
    obtain ⟨s,hs,x,hx,hxs⟩ := ha
    exact ⟨x,hx,hxs.trans (clip_anti_right ((h.reach a).nest hi.1 hs.1 hs.2) _ _)⟩
  refine (b.integrated_lower (f := fun a j => cost M (L a) j t / μ a)
    (l := Mask.lit μ) b.ok_zero hj hj.1 ht.le ?_ r (by simpa)).mono fun a ha => by
      simpa [(h.reach a).cost_zero ht.le] using ha
  intro i k hi _ hik d hd
  filter_upwards [Mask.lit_pos,low i hi d hd] with a ha hx
  obtain ⟨x,hx,hxt⟩ := hx
  rw [← sub_div, le_div_iff₀ ha]
  exact le_trans (by apply le_of_eq; ring) ((h.reach a).slope hi.1 hik ht.le hx hxt)

namespace View
variable (h : View M L μ b)
include h

theorem attain_parts (Ω : A) (hj : b.ok j) (ht : 0 ≤ t) :
    Tendsto (fun p : Finpartition Ω => ∑ a ∈ p.parts, cost M (L a) j t) atBot
      (𝓝 (μ Ω * (t*b.area j))) :=
  h.mass.tendsto_parts h.nonneg Ω
    (fun a ha => by simp [cost,(h.fence a).null hj ht ha])
    ((h.attain hj ht).mono_left (Mask.lit_mono μ (Mask.bits_le Ω)))

omit [RankCC Λ] in
theorem sec (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) (ht : 0 ≤ t) :
    Tendsto (fun a => clip M (L a j t) ((j-i)*t) / μ a) (Mask.lit μ)
      (𝓝 (t * (b.area j - b.area i))) := by
  rw [mul_sub]
  exact ((h.attain hj ht).sub (h.attain hi ht)).congr fun a => by
    rw [← sub_div,(h.reach a).sec hi.1 hij ht]

theorem sec_parts (Ω : A) (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j) (ht : 0 ≤ t) :
    Tendsto (fun p : Finpartition Ω => ∑ a ∈ p.parts, clip M (L a j t) ((j-i)*t))
      atBot (𝓝 (μ Ω * (t * (b.area j - b.area i)))) :=
  h.mass.tendsto_parts h.nonneg Ω
    (fun a ha => by simp [(h.fence a).null hj ht ha])
    ((h.sec hi hj hij ht).mono_left (Mask.lit_mono μ (Mask.bits_le Ω)))

theorem tendsto_size (hj : b.ok j) :
    Tendsto (fun a => size M (slit M (L a) j) / μ a) (Mask.lit μ) (𝓝 (b.B j)) := by
  rw [tendsto_order]
  refine ⟨?_, fun _ hr => Mask.lit_pos.mono fun a ha =>
    ((div_le_iff₀' ha).mpr ((h.fence a).bound hj)).trans_lt hr⟩
  intro r hr
  rcases hj.1.eq_or_lt with rfl|hjp
  · rw [b.zero] at hr
    exact Mask.lit_pos.mono fun _ ha => hr.trans_le (div_nonneg (gap_nonneg ..) ha.le)
  obtain ⟨i,hip,hij,hi⟩ := b.approach hj hjp hr
  have hik : b.ok i := ⟨hip.le,hij.le.trans hj.2⟩
  have hh : (j-i)*r < 1 * (b.area j - b.area i) :=
    (mul_lt_mul_of_pos_left hi (sub_pos.mpr hij)).trans_le
      (by simpa using b.area_lower hik hj hij.le)
  filter_upwards [Mask.lit_pos,
    (h.sec hik hj hij.le zero_le_one).eventually (lt_mem_nhds hh)] with a ha hh
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hij.le)
  refine hh.trans_le ?_
  rw [mul_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((h.reach a).clip_le hj.1 zero_le_one (sub_nonneg.mpr hij.le)) ha.le

end View
end OAI.NumberTheory.Langlands.LatticeModifications.Pane
