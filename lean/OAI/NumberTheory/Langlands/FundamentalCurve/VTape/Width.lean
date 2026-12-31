module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Deletion

/-! Effective width coordinates: secants, product bound, continuity, splitting, rotation. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

variable {t : VTape R G}
open Ctx
variable {x y : Ctx R.Bundle} {ι : Type}
variable {S : Finset ι} {p : ι → t.Seat x} {w : ι → ℝ}
variable {P : ι → ι → LProfile G} {A : ι → LProfile G}

variable {k l : ι → ℝ} {i : ι}

lemma cost_nonneg : 0 ≤ cost S P i :=
  Finset.sum_nonneg fun _ _ => (P _ _).moment_nonneg

lemma cost_insert [DecidableEq ι] (hi : i ∉ S) (hs : SymEdges (insert i S) P)
    (j : ι) (hj : j ∈ insert i S) :
    cost (insert i S) P j = (P i j).mass + cost S P j := by
  rw [cost, Finset.sum_insert hi, ← hs.rev i (by simp) j hj,
    LProfile.moment_rev, cost]

lemma rank_eq_vol (he : ∀ i ∈ S, w i = k i + cost S P i) : t.rank S w P = t.vol S k P :=
  rank_congr he (fun _ _ _ _ => rfl)

namespace Valid

variable (h : t.Valid)
include h

lemma vol_nonneg : 0 ≤ t.vol S k P := h.rank_nonneg

lemma vol_empty : t.vol ∅ k P = 1 := h.rank_empty

section
variable [DecidableEq ι] (hi : i ∉ S) (hs : SymEdges (insert i S) P)
include hi hs

lemma rk_opposite (hp : t.Whole S p (k + cost (insert i S) P)) :
    rk (t.query S p P (P i)) / t.k.mult ^ S.card = t.vol S k P := by
  apply h.rk_query hp hs.of_insert
  intro j hj
  simp [cost_insert hi hs j (by simp [hj])]
  ring

lemma vol_width (he : ∀ j ∈ S, l j = k j) :
    t.vol (insert i S) k P - t.vol (insert i S) l P ≤ max (k i - l i) 0 * t.vol S k P := by
  by_cases hw : ∀ j ∈ S, 0 ≤ (k + cost (insert i S) P) j
  · obtain ⟨_, _, hp⟩ := t.exists_whole hw
    rw [vol, h.rank_insert hi hp hs, vol,
      h.rank_insert hi (hp.congr fun j hj => by simp [he j hj]) hs]
    rcases le_total (k i) (l i) with hle | hle
    · rw [max_eq_right (by linarith), zero_mul, sub_nonpos]
      exact div_le_div_of_nonneg_right (Degree.capacity_monotone _ _
        (add_le_add_left hle _)) (pow_nonneg h.mult_pos.le _)
    · rw [max_eq_left (by linarith), ← h.rk_opposite hi hs hp, ← sub_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (pow_nonneg h.mult_pos.le _)
      simp only [Pi.add_apply]
      apply (Degree.capacity_sub_le _ _ (add_le_add_left hle _)).trans
      rw [add_sub_add_right_eq_sub]
  · rw [vol, rank_zero (fun h' => hw (fun j hj => h' j (by simp [hj])))]
    exact (sub_nonpos.mpr h.vol_nonneg).trans (mul_nonneg (le_max_right _ _) h.vol_nonneg)

lemma rank_eq_zero (hw : w i ≤ 0) : t.rank (insert i S) w P = 0 := by
  by_cases hw' : ∀ j ∈ insert i S, 0 ≤ w j
  · obtain ⟨_, _, hp⟩ := t.exists_whole (S := S) (fun j hj => hw' j (by simp [hj]))
    rw [h.rank_insert hi hp hs, capacity_eq_zero (h.neutral_whole hp).space _ hw, zero_div]
  · exact rank_zero hw'

private lemma vol_eq_zero_aux (hk : k i ≤ 0) : t.vol (insert i S) k P = 0 := by
  induction S using Finset.induction with
  | empty =>
    apply h.rank_eq_zero hi hs
    have hd := hs.diag i (by simp)
    simpa [cost, hd]
  | insert j S hj ih =>
    have hji : j ≠ i := by rintro rfl; exact hi (by simp)
    rw [Finset.insert_comm] at hs ⊢
    have hj' : j ∉ insert i S := by simp [hji,hj]
    specialize ih (fun him => hi (by simp [him])) hs.of_insert
    let l := Function.update k j (-(cost (insert j (insert i S)) P j))
    have hz : t.vol (insert j (insert i S)) l P = 0 := by
      apply h.rank_eq_zero hj' hs
      simp [l]
    have hv := h.vol_width hj' hs (l := l)
      (fun a ha => Function.update_of_ne (ne_of_mem_of_not_mem ha hj') _ _)
    rw [ih, mul_zero, hz, sub_zero] at hv
    exact le_antisymm hv h.vol_nonneg

lemma vol_le_mul : t.vol (insert i S) k P ≤ max (k i) 0 * t.vol S k P := by
  have hv := h.vol_width hi hs (l := Function.update k i 0)
    (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)
  rwa [h.vol_eq_zero_aux hi hs (k := Function.update k i 0) (by simp),
    Function.update_self, sub_zero, sub_zero] at hv

end

lemma vol_eq_zero (hs : SymEdges S P) (hi : i ∈ S) (hk : k i ≤ 0) : t.vol S k P = 0 := by
  classical
  rw [← Finset.insert_erase hi] at hs ⊢
  exact h.vol_eq_zero_aux (Finset.notMem_erase _ _) hs hk

lemma vol_le_prod (hs : SymEdges S P) : t.vol S k P ≤ ∏ i ∈ S, max (k i) 0 := by
  classical
  induction S using Finset.induction with
  | empty => rw [h.vol_empty, Finset.prod_empty]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (h.vol_le_mul hi hs).trans
      (mul_le_mul_of_nonneg_left (ih hs.of_insert) (le_max_right _ _))

lemma vol_sub_bound [DecidableEq ι] (hs : SymEdges S P) {b : ι → ℝ}
    (hk : ∀ i ∈ S, k i ≤ b i) (hl : ∀ i ∈ S, l i ≤ b i) :
    t.vol S k P - t.vol S l P ≤
      ∑ i ∈ S, max (k i - l i) 0 * ∏ j ∈ S.erase i, max (b j) 0 := by
  let z (U : Finset ι) (i : ι) := if i ∈ U then k i else l i
  have hz (U : Finset ι) (j : ι) (hj : j ∈ S) : z U j ≤ b j := by
    dsimp [z]; split
    · exact hk j hj
    · exact hl j hj
  have aux (U : Finset ι) (hu : U ⊆ S) :
      t.vol S (z U) P - t.vol S l P ≤
      ∑ i ∈ U, max (k i - l i) 0 * ∏ j ∈ S.erase i, max (b j) 0 := by
    induction U using Finset.induction with
    | empty => simp [z]
    | insert i U hi ih =>
      have hiS := hu (Finset.mem_insert_self i U)
      rw [Finset.sum_insert hi, ← sub_add_sub_cancel _ (t.vol S (z U) P)]
      apply add_le_add _ (ih ((Finset.subset_insert ..).trans hu))
      nth_rw 1 2 [← Finset.insert_erase hiS]
      have hs' : SymEdges (insert i (S.erase i)) P := by rwa [Finset.insert_erase hiS]
      have he : ∀ j ∈ S.erase i, z U j = z (insert i U) j :=
        fun j hj => by simp [z, (Finset.mem_erase.mp hj).1]
      apply (h.vol_width (Finset.notMem_erase _ _) hs' he).trans
      rw [show z U i = l i from ite_eq_right hi, show z (insert i U) i = k i from ite_eq_left (by simp)]
      refine mul_le_mul_of_nonneg_left ((h.vol_le_prod hs'.of_insert).trans ?_) (le_max_right ..)
      exact Finset.prod_le_prod₀ (fun _ _ => le_max_right ..) (fun j hj =>
        max_le_max (hz _ j (Finset.mem_of_mem_erase hj)) le_rfl)
  have hv : t.vol S (z S) P = t.vol S k P :=
    vol_congr (fun _ hj => ite_eq_left hj) (fun _ _ _ _ => rfl)
  rw [← hv]
  exact aux S le_rfl

lemma vol_mono (hs : SymEdges S P) (hle : ∀ i ∈ S, k i ≤ l i) :
    t.vol S k P ≤ t.vol S l P := by
  classical
  rw [← sub_nonpos]
  apply (h.vol_sub_bound hs hle (fun _ _ => le_refl _)).trans
  exact Finset.sum_nonpos (fun i hi => by rw [max_eq_right (sub_nonpos.mpr (hle i hi)), zero_mul])

lemma tendsto_vol (hs : SymEdges S P) {α : Type*} {m : Filter α} {f : α → ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (fun x => f x i) m (𝓝 (k i))) :
    Tendsto (fun x => t.vol S (f x) P) m (𝓝 (t.vol S k P)) := by
  classical
  have aux {f g : α → ι → ℝ} (hf : ∀ i ∈ S, Tendsto (fun x => f x i) m (𝓝 (k i)))
      (hg : ∀ i ∈ S, Tendsto (fun x => g x i) m (𝓝 (k i))) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ x in m, t.vol S (f x) P - t.vol S (g x) P < ε := by
    let b (x : α) (i : ι) := max (f x i) (g x i)
    have ht : Tendsto (fun x => ∑ i ∈ S, max (f x i - g x i) 0 *
        ∏ j ∈ S.erase i, max (b x j) 0) m (𝓝 0) := by
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∑ _i ∈ S, 0) by simp]
      refine tendsto_finsetSum _ fun i hi => ?_
      have hu : Tendsto (fun x => ∏ j ∈ S.erase i, max (b x j) 0)
          m (𝓝 (∏ j ∈ S.erase i, max (max (k j) (k j)) 0)) :=
        tendsto_finsetProd _ fun j hj =>
          have hh := Finset.mem_of_mem_erase hj
          ((hf j hh).max (hg j hh)).max tendsto_const_nhds
      simpa using (((hf i hi).sub (hg i hi)).max (tendsto_const_nhds (x := 0))).mul hu
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with x hx
    exact (h.vol_sub_bound hs (b := b x) (fun _ _ => le_max_left ..)
      (fun _ _ => le_max_right ..)).trans_lt hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [aux (g := fun _ => k) hf (fun _ _ => tendsto_const_nhds) hε,
    aux (f := fun _ => k) (fun _ _ => tendsto_const_nhds) hf hε] with x ha hb
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, ha⟩

lemma rank_mono (hs : SymEdges S P) (hle : ∀ i ∈ S, k i ≤ l i) :
    t.rank S k P ≤ t.rank S l P := by
  have hr (w : ι → ℝ) : t.rank S w P = t.vol S (w - cost S P) P := by
    rw [vol, sub_add_cancel]
  rw [hr, hr]
  exact h.vol_mono hs (fun i hi => sub_le_sub (hle i hi) le_rfl)

lemma tendsto_rank (hs : SymEdges S P) {α : Type*} {m : Filter α} {f : α → ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (fun x => f x i) m (𝓝 (w i))) :
    Tendsto (fun x => t.rank S (f x) P) m (𝓝 (t.rank S w P)) := by
  simpa [vol] using h.tendsto_vol hs (k := w - cost S P) (f := fun x => f x - cost S P)
    (fun i hi => (hf i hi).sub tendsto_const_nhds)

variable [DecidableEq ι] (hi : i ∉ S) (hs : SymEdges (insert i S) P)
include hi hs

lemma rank_split (hz : ∀ j ∈ S, P i j = 0) :
    t.rank (insert i S) w P = max (w i) 0 * t.rank S w P := by
  rcases le_total (w i) 0 with hw | hw
  · rw [max_eq_right hw, zero_mul, h.rank_eq_zero hi hs hw]
  by_cases hnn : ∀ j ∈ S, 0 ≤ w j
  · obtain ⟨_, p, hp⟩ := t.exists_whole hnn
    have hn := h.neutral_whole hp
    rw [max_eq_left hw, (hp.snoc hi hw).rank_eq, hp.rank_eq, h.sec_snoc hn hi hw hs, query,
      h.tests_top hz, inf_top_eq, h.sect.sections_clear hw hn.space (h.clear_sec hn),
      Sb.rk_tRight_sub, Finset.card_insert_of_notMem hi, pow_succ]
    change _ * (t.k.T (w i)).rank / _ = _
    rw [h.ranks.source.rank hw]
    have := h.mult_pos
    field_simp
  · rw [rank_zero (fun h' => hnn (fun j hj => h' j (by simp [hj]))),
      rank_zero hnn, mul_zero]

lemma vol_split (hz : ∀ j ∈ S, P i j = 0) :
    t.vol (insert i S) w P = max (w i) 0 * t.vol S w P := by
  have hc : cost (insert i S) P i = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [hs.diag _ hj, LProfile.moment_zero]
    · rw [hz j hj', LProfile.moment_zero]
  rw [vol, h.rank_split hi hs hz, Pi.add_apply, hc, add_zero]
  congr 1
  exact rank_eq_vol (fun j hj => by
    rw [Pi.add_apply, cost_insert hi hs j (by simp [hj]), hz j hj]
    simp)

variable {Q : ι → ι → LProfile G}
variable (sq : SymEdges (insert i S) Q)
variable (same : ∀ j ∈ S, ∀ k ∈ S, Q j k = P j k)
variable (z : TimeGroup G) (rot : ∀ j ∈ S, Q i j = (P i j).right z)
include sq same rot

lemma rank_rotate {v : ι → ℝ} (hw : ∀ j ∈ S, v j = w j) (hw' : v i = scale z * w i) :
    t.rank (insert i S) v Q = scale z * t.rank (insert i S) w P := by
  by_cases hnn : ∀ j ∈ S, 0 ≤ w j
  · obtain ⟨_, p, hp⟩ := t.exists_whole hnn
    have hn := h.neutral_whole hp
    rw [h.rank_insert hi (hp.congr hw) sq, h.rank_insert hi hp hs,
      query_congr (fun _ _ => rfl) same rot,
      ← h.act_query hn, hw', h.sect.capacity_act (h.core_query hn), mul_div_assoc]
  · rw [rank_zero (w := w) (fun h' => hnn (fun j hj => h' j (by simp [hj]))), mul_zero]
    exact rank_zero fun h' => hnn (fun j hj => by rw [← hw j hj]; exact h' j (by simp [hj]))

lemma vol_rotate {v : ι → ℝ} (hw : ∀ j ∈ S, v j = w j) (hw' : v i = scale z * w i) :
    t.vol (insert i S) v Q = scale z * t.vol (insert i S) w P := by
  apply h.rank_rotate hi hs sq same z rot
  · intro j hj
    have hm : j ∈ insert i S := by simp [hj]
    rw [Pi.add_apply, Pi.add_apply, hw j hj, cost_insert hi hs j hm, cost_insert hi sq j hm,
      rot j hj, LProfile.mass_right]
    congr 2
    exact Finset.sum_congr rfl (fun k hk => by rw [same j hj k hk])
  · rw [Pi.add_apply, Pi.add_apply, hw', mul_add]
    congr 1
    rw [cost, cost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · rw [hs.diag _ hj, sq.diag _ hj, LProfile.moment_zero, mul_zero]
    · rw [rot j hj', LProfile.moment_right]
      rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid
