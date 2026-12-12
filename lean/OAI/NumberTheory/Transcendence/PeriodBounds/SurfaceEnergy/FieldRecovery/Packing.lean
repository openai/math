module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import OAI.NumberTheory.Transcendence.Shared.Cover

/-!
# Metric tapes: the smooth case, and packing

* Hölder bounds on compact sets from local bounds.
* `SurfaceMetric.Tame`: locally bi-Lipschitz metrics. Bridge to `SurfaceEnergy.Hold`, `SurfaceEnergy.Lip`.
* Tame on compact gives Tape (all the required geometry for sampling).
* A helper for packing, applied here and also to triangle metrics.

`gather`/`gather_all`: modified adaptation of `LineBundle.compact_eventually` and
`Fold.uniform_compact`, avoiding heavy imports. As noted in
Analytic.Cutoffs.KahlerMetricBounds, the latter adapts
`IsCompact.eventually_forall_of_forall_eventually` in Mathlib/Topology/Compactness/Compact,
which carries this notice:

    Copyright (c) 2017 Johannes Hölzl. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: Johannes Hölzl, Mario Carneiro, Yury Kudryashov
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy SurfaceEnergy.FieldRecovery Set Metric Filter
open scoped Topology NNReal

namespace SurfaceEnergy.FieldRecovery

theorem gather {X ι : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {l : Filter ι} {P : ι → X → Prop}
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, P i y) :
    ∀ᶠ i in l, ∀ y ∈ s, P i y := by
  have : ∀ᶠ z in l ×ˢ 𝓝ˢ s, P z.1 z.2 := by
    refine hs.mem_prod_nhdsSet_of_forall fun x hx => ?_
    obtain ⟨U, hu, h⟩ := h x hx
    exact mem_prod_iff.mpr ⟨_, h, U, hu, fun _ hz => hz.1 _ hz.2⟩
  exact this.curry.mono fun _ hi => hi.self_of_nhdsSet

theorem gather_all {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    {l : Filter ι} {P : ι → X → Prop}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, P i y) :
    ∀ᶠ i in l, ∀ y, P i y := by
  filter_upwards [gather (P := P) isCompact_univ (fun x _ => h x)] with i hi y
  exact hi y (mem_univ _)

theorem rpow_down {x a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    x ^ b ≤ x ^ a :=
  Real.rpow_le_rpow_of_exponent_ge_of_imp hx hx' hab (fun _ hb => (hab.trans_eq hb).antisymm ha)

section
variable {S X : Type*} [PseudoMetricSpace S] [PseudoMetricSpace X]

theorem compact_holder {K : Set S} (hK : IsCompact K) {f : S → X}
    (hf : ∀ x ∈ K, ∃ C α : ℝ≥0, 0 < α ∧ ∃ D ∈ 𝓝 x, HolderOnWith C α f D) :
    ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α f K := by
  have near : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ y, dist x y < δ →
      dist (f x) (f y) ≤ δ⁻¹ * dist x y ^ δ := by
    refine gather hK fun z hz => ?_
    obtain ⟨C, α, ha, D, hd, hl⟩ := hf z hz
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hd
    refine ⟨ball z (r / 2), ball_mem_nhds _ (by positivity), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr), Ioo_mem_nhdsGT zero_lt_one,
      Ioo_mem_nhdsGT (NNReal.coe_pos.mpr ha),
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (C : ℝ))]
      with δ hd' h1 h2 h3 x hx y hy
    have hx' : dist x z < r/2 := hx
    have hy' : dist y z < r := by
      calc
        _ ≤ dist y x + dist x z := dist_triangle ..
        _ < r/2 + r/2 := add_lt_add (by rw [dist_comm]; exact hy.trans hd'.2) hx'
        _ = _ := add_halves _
    refine (hl.dist_le (h (hx'.trans (half_lt_self hr))) (h hy')).trans ?_
    exact mul_le_mul h3 (rpow_down dist_nonneg (hy.trans h1.2).le hd'.1.le h2.2.le)
      (by positivity) (C.coe_nonneg.trans h3)
  obtain ⟨δ, h, hd⟩ := (near.and self_mem_nhdsWithin).exists
  change 0 < δ at hd
  have hc : ContinuousOn f K := by
    intro x hx
    obtain ⟨_, _, ha, _, hn, hl⟩ := hf x hx
    exact ((hl.continuousOn ha).continuousAt hn).continuousWithinAt
  obtain ⟨D, hb⟩ := Metric.isBounded_iff.mp (hK.image_of_continuousOn hc).isBounded
  let C : ℝ≥0 := ⟨max δ⁻¹ (D / δ ^ δ), (inv_nonneg.mpr hd.le).trans (le_max_left ..)⟩
  refine ⟨C, ⟨δ, hd.le⟩, NNReal.coe_pos.mp hd, fun x hx y hy => ?_⟩
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (C : ℝ) * dist x y ^ δ
  rcases lt_or_ge (dist x y) δ with hl | hr
  · exact (h x hx y hl).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  calc
    _ ≤ D := hb (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    _ ≤ C * δ ^ δ := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hr hd.le) C.coe_nonneg

end
end SurfaceEnergy.FieldRecovery

namespace SurfaceMetric.Tame

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]

theorem src (ht : Tame S) (t : Tile S) {z : ℂ} (hz : z ∈ t.source) :
    ∃ C, ∃ U ∈ 𝓝 z, LipschitzOnWith C t U :=
  t.open_source.nhdsWithin_eq hz ▸ (ht t).1 hz

theorem tgt (ht : Tame S) (t : Tile S) {x : S} (hx : x ∈ t.target) :
    ∃ C, ∃ U ∈ 𝓝 x, LipschitzOnWith C (t.symm) U :=
  t.open_target.nhdsWithin_eq hx ▸ (ht t).2 hx

variable {X : Type*} [PseudoMetricSpace X] {f : S → X}

theorem germ (ht : Tame S) (t : Tile S) {z : ℂ} (hz : z ∈ t.source) {α : ℝ≥0} :
    (∃ C, ∃ D ∈ 𝓝 z, HolderOnWith C α (f ∘ t) D) ↔
      ∃ C, ∃ D ∈ 𝓝 (t z), HolderOnWith C α f D := by
  constructor
  · rintro ⟨C, D, hd, hl⟩
    have hx := t.map_source hz
    obtain ⟨K, U, hu, hm⟩ := ht.tgt t hx
    let V := U ∩ t.target ∩ t.symm ⁻¹' D
    have hv : V ∈ 𝓝 (t z) :=
      inter_mem (inter_mem hu (t.open_target.mem_nhds hx))
        (t.symm.continuousAt hx (by rwa [t.left_inv hz]))
    have hb := hl.comp (hm.holderOnWith.mono (show V ⊆ U from fun _ h => h.1.1))
      (fun _ h => h.2)
    rw [mul_one] at hb
    refine ⟨C * K ^ (α : ℝ), V, hv, fun a ha b hb' => ?_⟩
    simpa only [Function.comp_apply, t.right_inv ha.1.2, t.right_inv hb'.1.2]
      using hb.edist_le ha hb'
  · rintro ⟨C, D, hd, hl⟩
    obtain ⟨K, U, hu, hm⟩ := ht.src t hz
    refine ⟨C * K ^ (α : ℝ), U ∩ t ⁻¹' D, inter_mem hu (t.continuousAt hz hd), ?_⟩
    simpa only [mul_one] using hl.comp (hm.holderOnWith.mono
      (show U ∩ t ⁻¹' D ⊆ U from inter_subset_left)) (fun _ h => h.2)

variable [IsSurface S]

theorem hold_iff_local (ht : Tame S) :
    Hold f ↔ ∀ x : S, ∃ C α : ℝ≥0, 0 < α ∧ ∃ D ∈ 𝓝 x, HolderOnWith C α f D := by
  constructor
  · intro h x
    obtain ⟨t, hz, rfl⟩ := Tile.exists_center x
    obtain ⟨C, α, ha, hb⟩ := h t 0 hz
    obtain ⟨K, hk⟩ := (ht.germ t hz).mp ⟨C, hb⟩
    exact ⟨K, α, ha, hk⟩
  · intro h t z hz
    obtain ⟨C, α, ha, hb⟩ := h (t z)
    obtain ⟨K, hk⟩ := (ht.germ t hz).mpr ⟨C, hb⟩
    exact ⟨K, α, ha, hk⟩

theorem lip_iff_local (ht : Tame S) : Lip f ↔ LocallyLipschitz f := by
  constructor
  · intro h x
    obtain ⟨t, hz, rfl⟩ := Tile.exists_center x
    have g := ht.germ (f := f) t hz (α := 1)
    simp only [holderOnWith_one] at g
    exact g.mp ((t.open_source.nhdsWithin_eq hz) ▸ h t hz)
  · intro h t z hz
    have g := ht.germ (f := f) t hz (α := 1)
    simp only [holderOnWith_one] at g
    rw [t.open_source.nhdsWithin_eq hz]
    exact g.mpr (h _)

variable [CompactSpace S]

theorem hold_iff (ht : Tame S) :
    Hold f ↔ ∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α f := by
  rw [ht.hold_iff_local]
  constructor
  · intro h
    simpa only [holderOnWith_univ] using compact_holder isCompact_univ (fun x _ => h x)
  · rintro ⟨C, α, ha, hl⟩ x
    exact ⟨C, α, ha, univ, univ_mem, hl.holderOnWith _⟩

theorem lip_iff (ht : Tame S) :
    Lip f ↔ ∃ C, LipschitzWith C f := by
  rw [ht.lip_iff_local]
  constructor
  · intro h
    simpa only [lipschitzOnWith_univ] using
      h.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
  · rintro ⟨_, h⟩
    exact h.locallyLipschitz

end SurfaceMetric.Tame

namespace SurfaceEnergy.FieldRecovery

/-- Helper for `Tape.pack`: quadratic packing on (e.g.) a triangulation. -/
theorem splint {S : Type} (d : S → S → ℝ) {J : Type*} [Finite J] (f : J → ℂ → S)
    (D : J → Set ℂ)
    (bounded : ∀ j, Bornology.IsBounded (D j))
    (lip : ∀ j, ∃ L : ℝ, ∀ x ∈ D j, ∀ y ∈ D j, d (f j x) (f j y) ≤ L * dist x y)
    (cover : ∀ x : S, ∃ j, x ∈ f j '' D j) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (ι : Type) (_ : Finite ι) (x : ι → S),
      Pairwise (fun i k => h ≤ d (x i) (x k)) → (Nat.card ι : ℝ) * h ^ 2 ≤ C := by
  classical
  choose L hl using lip
  choose R hr using fun j => (bounded j).subset_closedBall 0
  let := Fintype.ofFinite J
  refine ⟨∑ j, (1 + 2 * max (R j) 0 * max (L j) 1) ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh ι hi x sep
  let := Fintype.ofFinite ι
  choose g z hz eq using fun i => cover (x i)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := g) (fun _ _ => Finset.mem_univ _),
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  let a := max (L j) 1
  let b := max (R j) 0
  have ha : 0 < a := zero_lt_one.trans_le (le_max_right ..)
  have hb : 0 ≤ b := le_max_right ..
  let t := Finset.univ.filter fun i => g i = j
  have lift (i) (hi : i ∈ t) : z i ∈ D j ∧ f j (z i) = x i := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact ⟨hz i, eq i⟩
  have bd i (hi : i ∈ t) : dist (z i) 0 ≤ b :=
    (mem_closedBall.mp (hr j (lift i hi).1)).trans (le_max_left ..)
  have sep' : (t : Set ι).Pairwise (fun i k => h / a ≤ dist (z i) (z k)) := by
    intro i hi k hk hik
    refine (div_le_iff₀' ha).mpr ((sep hik).trans ?_)
    rw [← (lift i hi).2, ← (lift k hk).2]
    exact (hl j _ (lift i hi).1 _ (lift k hk).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  have hp := hh.1
  have bound := Packing.card_le (div_pos hp ha) hb t z 0 bd sep'
  rw [Complex.finrank_real_complex] at bound
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (sq_nonneg h)
    _ = (h + 2 * b * a) ^ 2 := by field_simp
    _ ≤ (1 + 2 * b * a) ^ 2 := pow_le_pow_left₀ (by positivity) (by gcongr; exact hh.2.le) _

end SurfaceEnergy.FieldRecovery

namespace SurfaceMetric.Tame

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]

private theorem round (ht : Tame S) :
    ∀ᶠ A : ℝ in atTop, ∀ x : S, ∃ t : Tile S, t 0 = x ∧ ∀ h ∈ Ioc (0 : ℝ) A⁻¹,
      Lens A h t h := by
  refine gather_all fun x => ?_
  obtain ⟨t, hz, rfl⟩ := Tile.exists_center x
  obtain ⟨K, U, hu, hk⟩ := ht.src t hz
  obtain ⟨L, V, hv, hl⟩ := ht.tgt t (t.map_source hz)
  obtain ⟨r, hr, br⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hu (t.open_source.mem_nhds hz))
  obtain ⟨R, hR, bR⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hv (t.open_target.mem_nhds (t.map_source hz)))
  refine ⟨(closedBall (t 0) (R / 2)) ∩ t '' closedBall 0 (r / 2),
    inter_mem (closedBall_mem_nhds _ (half_pos hR))
      (t.image_mem_nhds hz (closedBall_mem_nhds _ (half_pos hr))), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (K : ℝ),
    eventually_ge_atTop (L : ℝ),
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds (half_pos hr)),
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds (half_pos hR))]
    with A hA kA lA Ar AR y hy
  rcases hy with ⟨dy, z, dz, rfl⟩
  have Tz := br (closedBall_subset_closedBall (half_le_self hr.le) dz)
  have Ty := bR (closedBall_subset_closedBall (half_le_self hR.le) dy)
  have Ap := zero_lt_one.trans_le hA
  let t' := t.affine 1 z one_ne_zero
  have c : t' 0 = t z := by simp [t']
  refine ⟨t', c, fun h hh => ?_⟩
  have hp := hh.1
  have shift (w : ℂ) : dist (1*w+z) z = dist w 0 := by simp
  have map (w : ℂ) (hw : dist w 0 ≤ h) : 1*w+z ∈ U ∩ t.source := by
    apply br
    apply mem_closedBall.mpr
    calc
      _ ≤ _ := dist_triangle _ z _
      _ ≤ r/2 + r/2 := add_le_add (by rw [shift]; exact hw.trans (hh.2.trans Ar.le)) dz
      _ = _ := add_halves _
  refine ⟨hA, hp, hp, fun w hw => (map w hw).2, ?_, ?_⟩
  · intro s hs hs'
    rw [c]
    intro x hx
    have sh : s ^ A ≤ s := by
      simpa using rpow_down hs.le hs' zero_le_one hA
    have small : dist x (t z) ≤ h := calc
      _ ≤ _ := mem_closedBall.mp hx
      _ ≤ h := (div_le_self (by positivity) hA).trans
        (mul_le_of_le_one_left hp.le (sh.trans hs'))
    have tx := bR (show x ∈ closedBall (t 0) R by
      apply mem_closedBall.mpr
      calc
        _ ≤ _ := dist_triangle _ (t z) _
        _ ≤ R/2 + R/2 := add_le_add (small.trans (hh.2.trans AR.le)) dy
        _ = _ := add_halves _)
    refine ⟨t.symm x - z, ?_, by simp [t', t.right_inv tx.2]⟩
    rw [mem_closedBall, ← shift, one_mul, sub_add_cancel]
    calc
      _ ≤ L * dist x (t z) := by
        simpa only [t.left_inv Tz.2] using hl.dist_le_mul x tx.1 _ Ty.1
      _ ≤ A * dist x (t z) := mul_le_mul_of_nonneg_right lA dist_nonneg
      _ ≤ s ^ A * h := (le_div_iff₀' Ap).mp hx
      _ ≤ _ := mul_le_mul_of_nonneg_right sh hp.le
  · rintro s hs hs' _ ⟨w, hw, rfl⟩
    rw [c, mem_closedBall]
    have dw := mem_closedBall.mp hw
    have sh : s ≤ s ^ (1/A) := by
      simpa only [Real.rpow_one] using
        rpow_down hs.le hs' (by positivity) (div_le_self zero_le_one hA)
    calc
      _ ≤ K * dist (1*w+z) z :=
        hk.dist_le_mul _ (map w (dw.trans (mul_le_of_le_one_left hp.le hs'))).1 _ Tz.1
      _ ≤ A * (s * h) := mul_le_mul kA (by rwa [shift]) dist_nonneg Ap.le
      _ = A * h * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sh (by positivity)

theorem tape (ht : Tame S) : Tape S := by
  constructor
  · obtain ⟨A, ha, h⟩ := ((eventually_ge_atTop 1).and ht.round).exists
    refine ⟨A, ha, ?_⟩
    have hp := inv_pos.mpr (zero_lt_one.trans_le ha)
    filter_upwards [Ioc_mem_nhdsGT hp] with r hr x
    obtain ⟨t, e, l⟩ := h x
    exact ⟨t, r, e, l r hr⟩
  · have cover (x : S) : ∃ (t : Tile S) (D : Set ℂ), Bornology.IsBounded D ∧
        t '' D ∈ 𝓝 x ∧ ∃ K, LipschitzOnWith K t D := by
      obtain ⟨t, hz, rfl⟩ := Tile.exists_center x
      obtain ⟨K, U, hu, hl⟩ := ht.src t hz
      obtain ⟨r, hr, br⟩ := Metric.mem_nhds_iff.mp hu
      exact ⟨t, ball 0 r, isBounded_ball, t.image_mem_nhds hz (ball_mem_nhds _ hr), K,
        hl.mono br⟩
    choose t D hb hu K hl using cover
    obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover _ (fun x _ => hu x)
    refine splint dist (fun j : s => t j) (fun j => D j)
      (fun j => hb j) (fun j => ⟨K j, (hl j).dist_le_mul⟩) ?_
    intro x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩

end SurfaceMetric.Tame
end OAI.NumberTheory.Transcendence.PeriodBounds
