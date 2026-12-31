module

public import OAI.NumberTheory.Langlands.Diagonal

/-!
Trimming profiles. For continuous profiles this gives rectangle tests
against one small outgoing cell.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LProfile

open _root_.MeasureTheory Filter Topology TimeGroup Set

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (P : LProfile G) (n : ℕ) (x : TimeGroup G)

def shave : LProfile G :=
  ofLE P (fun x => max ((P.trunc n) x - 1 / ((n : ℝ) + 1)) 0)
    (fun _ => le_max_right ..)
    (((P.trunc_lower n).add lowerSemicontinuous_const).sup lowerSemicontinuous_const)
    (fun x => max_le ((sub_le_self _ (by positivity)).trans (P.trunc_le n x)) (P.nonneg x))

lemma shave_apply :
    P.shave n x = max ((P.trunc n) x - 1 / ((n : ℝ) + 1)) 0 := rfl

lemma shave_mono : Monotone P.shave := by
  intro n m h x
  rw [shave_apply, shave_apply]
  refine max_le_max (sub_le_sub ?_ ?_) le_rfl
  · exact P.trunc_mono (Nat.cast_le.mpr h) x
  · gcongr

lemma shave_le : P.shave n ≤ P :=
  fun x => max_le ((sub_le_self _ (by positivity)).trans (P.trunc_le n x)) (P.nonneg x)

lemma tendsto_shave : Tendsto (fun n => P.shave n x) atTop (𝓝 (P x)) := by
  have ht : Tendsto (fun n : ℕ => P.trunc n x) atTop (𝓝 (P x)) :=
    tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually
      (P.eventually_trunc x)).mono fun _ h => h.symm)
  have h := (ht.sub tendsto_one_div_add_atTop_nhds_zero_nat).max
    (tendsto_const_nhds (x := (0 : ℝ)))
  rw [sub_zero, max_eq_left (P.nonneg x)] at h
  exact h

lemma tendsto_mass_of_le {F : ℕ → LProfile G} (hle : ∀ n, F n ≤ P)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (P x))) :
    Tendsto (fun n => (F n).mass) atTop (𝓝 P.mass) :=
  tendsto_integral_of_dominated_convergence P
    (fun n => (F n).measurable.aestronglyMeasurable)
    P.integrable
    (fun n => .of_forall fun x => by
      rw [Real.norm_of_nonneg ((F n).nonneg x)]
      exact hle n x)
    (.of_forall ht)

lemma tendsto_mass_shave : Tendsto (fun n => (P.shave n).mass) atTop (𝓝 P.mass) :=
  P.tendsto_mass_of_le P.shave_le P.tendsto_shave

lemma tendsto_moment_shave : Tendsto (fun n => (P.shave n).moment) atTop (𝓝 P.moment) := by
  simpa only [mass_rev] using
    P.rev.tendsto_mass_of_le (fun n => rev_mono (P.shave_le n))
      (fun x => tendsto_const_nhds.mul (P.tendsto_shave _))

lemma shave_pos (h : 0 < P.shave n x) :
    |x.1.toAdd| < n ∧ P.shave n x = P x - 1 / ((n : ℝ) + 1) := by
  classical
  rw [shave_apply, trunc_coe, indicator_apply] at h ⊢
  split at h
  next hx =>
    refine ⟨hx, ?_⟩
    rw [ite_eq_left hx, max_eq_left]
    exact ((lt_max_iff.mp h).resolve_right (lt_irrefl _)).le
  next =>
    exact absurd h (not_lt.mpr (max_le (sub_nonpos.mpr (by positivity)) le_rfl))

omit [Group G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
lemma compact_slab (T : ℝ) : IsCompact {x : TimeGroup G | |x.1.toAdd| ≤ T} := by
  convert IsCompact.prod
    (show IsCompact (Multiplicative.toAdd ⁻¹' Icc (-T) T) from (show IsCompact (Icc (-T) T) from isCompact_Icc))
    (isCompact_univ (X := G))
  ext x
  simp [abs_le]

lemma slack_shave (N : LProfile G) (hc : Continuous N) (hpos : ∀ x, 0 < N x)
    (T : ℝ) (ht : ∀ x, T < |x.1.toAdd| → P x ≤ N x) :
    ∀ᶠ n in atTop, P ≤ P.shave n + N := by
  obtain ⟨e,he,hle⟩ := (compact_slab T).exists_forall_le' hc.continuousOn (fun x _ => hpos x)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop T)] with n hn hT
  intro x
  rw [add_apply]
  rcases lt_or_ge T |x.1.toAdd| with h | h
  · exact (ht x h).trans (le_add_of_nonneg_left ((P.shave n).nonneg _))
  · rw [shave_apply, trunc_coe, indicator_of_mem (show x ∈ _ from h.trans_lt hT)]
    exact sub_le_iff_le_add.mp ((sub_le_sub le_rfl (hn.le.trans (hle x h))).trans
      (le_max_left ..))

/-- Tiny emission in a prescribed neighborhood U, height bound h. -/
def Tiny (U : Set (TimeGroup G)) (h : ℝ) :=
  ∀ x, 0 < P x → x ∈ U ∧ P x ≤ h

lemma Tiny.mono {P : LProfile G} {U U' : Set (TimeGroup G)} {h h' : ℝ}
    (ht : P.Tiny U h) (hu : U ⊆ U') (he : h ≤ h') : P.Tiny U' h' :=
  fun x hx => ⟨hu (ht x hx).1, (ht x hx).2.trans he⟩

lemma rect_shave (hp : Continuous P) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ h : ℝ, 0 < h ∧
      ∀ b : LProfile G, b.Tiny U h → P.Rect (P.shave n) b := by
  let M : Set ((TimeGroup G × ℝ) × TimeGroup G) :=
    {p | P p.2 - 1 / ((n : ℝ) + 1) + p.1.2 / scale (p.2 * p.1.1⁻¹) < P (p.2 * p.1.1⁻¹)}
  have ho : IsOpen M := by
    apply isOpen_lt
    · exact ((hp.comp continuous_snd).sub continuous_const).add
        (continuous_fst.snd.div (by unfold scale; fun_prop) (fun _ => (scale_pos _).ne'))
    · exact hp.comp (by fun_prop)
  obtain ⟨A, B, ha, _, h₁, hs, hm⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1,0))) (compact_slab n) ho (by
      rintro ⟨p,x⟩ ⟨(rfl : p = _), _⟩
      simp only [M, mem_ofPred, inv_one, mul_one, zero_div, add_zero]
      exact sub_lt_self _ (by positivity))
  obtain ⟨U, hu, H, hH, he⟩ := mem_nhds_prod_iff.mp (ha.mem_nhds (h₁ rfl))
  obtain ⟨h, hh, hle⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hH
  refine ⟨U, hu, h, hh, fun b hb x y hx hy => ?_⟩
  obtain ⟨hsx,eq⟩ := P.shave_pos n x hx
  rw [eq]
  refine le_of_lt (hm (a := ((y,b y),x))
    ⟨he ⟨(hb y hy).1, ?_⟩, hs hsx.le⟩)
  apply hle
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hy]
  exact (hb y hy).2

lemma rect_shave_finset {ι : Type*} (S : Finset ι) (F : ι → LProfile G)
    (hf : ∀ i ∈ S, Continuous (F i)) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ h : ℝ, 0 < h ∧
      ∀ b : LProfile G, b.Tiny U h → ∀ i ∈ S, (F i).Rect ((F i).shave n) b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨univ, univ_mem, 1, one_pos, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,hu,h,hh,hr⟩ := rect_shave (F i) n (hf i (by simp))
    obtain ⟨V,hv,k,hk,hs⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨_, inter_mem hu hv, min h k, lt_min hh hk, fun b hb j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hr _ (hb.mono inter_subset_left (min_le_left ..))
    · exact hs _ (hb.mono inter_subset_right (min_le_right ..)) _ hj

lemma Rect.right {P a b : LProfile G} (hr : P.Rect a b) (z : TimeGroup G) :
    P.Rect (a.right z) (b.right z) := by
  intro x y hx hy
  have e : x * z⁻¹ * (y * z⁻¹)⁻¹ = x * y⁻¹ := by group
  rw [← e]
  exact hr (show 0 < a (x * z⁻¹) from hx) (show 0 < b (y * z⁻¹) from hy)

end OAI.NumberTheory.Langlands.LProfile
