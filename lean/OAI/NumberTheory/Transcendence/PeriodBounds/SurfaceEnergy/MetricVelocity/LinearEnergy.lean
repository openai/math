module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScalarFaces
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Speed
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Reading linear data in energy

For reflection (*Arithmetic estimates* §C.8) we need scalar estimates near linear
data, and a decomposition formula.

* For the lower estimate we test displacements in a single
  direction, using the same inequality as for energy LSC.
  Here we don't require uniform Lipschitz bounds on solutions
  (or even Lipschitz up to the boundary).
* For the upper one, simultaneously modify in small disks to
  constant values, without spending much. We use an elementary
  shortcut based on Lipschitz extension with nearly optimal constant
  (with respect to a fixed metric).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing

open MeasureTheory Filter Metric Set
open MetricMesh MetricVelocity
open scoped Topology NNReal

private lemma plate : Plate patch :=
  ⟨isCompact_patch, interior_ae_patch.symm⟩

universe u

public theorem Digest.of_prerequisites : Digest.{u} where
  linear {_X} _ _ _ _ {L f} hf := by
    filter_upwards [plate.md hf, plate.speed_bound hf] with z h hb
    obtain ⟨E, _, _, A, hA, hN⟩ := h.representation
    have := FiniteDimensional.of_surjective A hA
    let e := (stdOrthonormalBasis ℝ E).repr
    let l := e.toContinuousLinearMap.comp A.toContinuousLinearMap
    have hl (v) : MetricVelocity.speed f z v = ‖l v‖ := (hN v).trans (e.norm_map _).symm
    refine ⟨Module.finrank ℝ E, ?_, l, ?_, e.surjective.comp hA, fun j => ?_, fun g => ?_⟩
    · simpa only [Complex.finrank_real_complex] using A.finrank_le_finrank_of_surjective hA
    · simpa only [funext hl] using h
    · refine (nib l j).opNorm_le_bound L.coe_nonneg fun v => ?_
      apply le_trans _ (hb v)
      rw [hl]
      exact PiLp.norm_apply_le (l v) j
    · have key (v) : quad (qField f z) v = ∑ j, (nib l j v) ^ 2 := by
        rw [← MetricVelocity.speed_sq, hl]
        exact EuclideanSpace.real_norm_sq_eq (l v)
      simp only [dirichlet, dens, key, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [level, ← dual_sq]
      rfl

private abbrev V := volume.real patch

-- Center for compactness arguments.
private abbrev Params := ℝ × Op × Nib

variable {a : Op} {l : Nib} {ε δ : ℝ}

private lemma near {P : Op → Prop} (h : ∀ᶠ b in 𝓝 a, P b) :
    ∀ᶠ p : Params in 𝓝 (0, a, l), ∀ b, dist b p.2.1 ≤ p.1 → P b := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  have ht : Continuous (fun p : Params => p.1 + dist p.2.1 a) := by fun_prop
  filter_upwards [(ht.tendsto (0, a, l)).eventually_lt_const (by simpa using hr)] with p hp b hb
  exact h (((dist_triangle b p.2.1 a).trans (add_le_add_left hb _)).trans_lt hp)

private lemma limit_level (ha : 0 < a.det) :
    Tendsto (fun p : Params => level p.2.1 p.2.2) (𝓝 (0, a, l)) (𝓝 (level a l)) := by
  have b : ContinuousAt (fun p : Params => p.2.1) (0, a, l) := by fun_prop
  have bi : ContinuousAt (fun p : Params => p.2.1.inverse) (0, a, l) :=
    (Op.continuousAt_inverse ha.ne').tendsto.comp b.tendsto
  exact ((((continuous_snd.snd.continuousAt.clm_comp bi).norm.pow 2).div_const _).mul
    ((ContinuousLinearMap.continuous_det.continuousAt.comp b).abs)).tendsto

/-! ### Lower estimate -/

private def Bottom (ε δ : ℝ) (a : Op) (l : Nib) : Prop :=
  ∀ {g : ℂ → Op}, MeshCosts.Good g → (∀ z ∈ patch, dist (g z) a ≤ δ) →
    ∀ u : ℂ → ℝ, LocallyLipschitzOn (interior patch) u →
      IntegrableOn (dirichlet g u) patch →
      (∀ z ∈ patch, dist (u z) (l z) ≤ δ) →
      V * level a l ≤ energy g u patch + ε

private def feeFor (v : ℂ) (b : Op) : ℝ :=
  ‖b v‖ ^ 2 / 2 / b.det

private lemma direction (ha : 0 < a.det) (l : Nib) :
    ∃ v, level a l = l v - feeFor v a := by
  let w := (InnerProductSpace.toDual ℝ ℂ).symm (l.comp a.inverse)
  have hn : ‖w‖ = ‖l.comp a.inverse‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
  have he : l (a.inverse w) = ‖w‖ ^ 2 := by
    calc
      _ = InnerProductSpace.toDual ℝ ℂ w w := by
        rw [show InnerProductSpace.toDual ℝ ℂ w = _ from
          (InnerProductSpace.toDual ℝ ℂ).apply_symm_apply (l.comp a.inverse)]
        rfl
      _ = _ := real_inner_self_eq_norm_sq w
  refine ⟨a.det • a.inverse w, ?_⟩
  rw [level, feeFor, map_smul, map_smul, (Op.isInvertible ha.ne').self_apply_inverse,
    norm_smul, Real.norm_of_nonneg ha.le, he, ← hn, smul_eq_mul, abs_of_pos ha]
  field_simp
  ring

private lemma feeFor_bound {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    {g : ℂ → Op} (hg : 0 < (g z).det) (v : ℂ) :
    MetricVelocity.speed u z v ≤ dirichlet g u z + feeFor v (g z) := by
  rw [dirichlet_real hu, MetricVelocity.speed, qField_of_hasFDerivAt hu.hasFDerivAt,
    quad_adjoint_comp_self, Real.sqrt_sq (norm_nonneg _), feeFor, abs_of_pos hg]
  set L := (fderiv ℝ u z).comp (g z).inverse
  rw [show fderiv ℝ u z v = L (g z v) from
    congrArg _ ((Op.isInvertible hg.ne').inverse_apply_self _).symm]
  apply (L.le_opNorm _).trans
  field_simp
  linarith only [sq_nonneg (‖L‖ * (g z).det - ‖g z v‖)]

private lemma bottom_of_test
    {k t : Set ℂ} (hk : IsCompact k) (ht : IsCompact t)
    (hkt : k ⊆ t) (htp : t ⊆ interior patch)
    {v : ℂ} {r P : ℝ} (hr : 0 < r) (room : Room k t v r)
    (hp : 0 ≤ P) (high : ∀ b, dist b a ≤ δ → feeFor v b < P)
    (profit : V * level a l < volume.real k * (l v - 2 * δ / r) - V * P + ε) :
    Bottom ε δ a l := by
  intro g hg close u hu hi track
  have ht' := htp.trans interior_subset
  obtain ⟨s, hs, hts, hsp⟩ := exists_compact_between ht isOpen_interior htp
  obtain ⟨C, hC⟩ := (hu.mono hsp).exists_lipschitzOnWith_of_compact hs
  have move := room _ ⟨hr.le, le_rfl⟩
  have diff := MetricVelocity.ae_differentiableAt (MetricVelocity.ae_interior_of_isOpen isOpen_interior) hu
  rw [Measure.restrict_congr_set interior_ae_patch] at diff
  suffices volume.real k * (l v - 2 * δ / r) ≤ energy g u patch + V * P by
    linarith only [this, profit]
  calc
    _ ≤ ∫ z in k, increment u v r z := by
      rw [← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const hk.measure_lt_top.ne)
        ((increment_cont hu.continuousOn (hkt.trans htp) (move.mono_right htp))
          |>.integrableOn_compact hk)
        hk.measurableSet fun z hz => ?_
      have p := track z (ht' (hkt hz))
      have q := track _ (ht' (move hz))
      rw [Real.dist_eq, abs_le] at p q
      rw [map_add, map_smul, smul_eq_mul] at q
      rw [increment, le_div_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne',
        dist_comm, Real.dist_eq]
      exact (show _ ≤ u (z + r • v) - u z by linarith only [p.2, q.1]).trans (le_abs_self _)
    _ ≤ ∫ z in t, MetricVelocity.speed u z v := increment_le hC hk ht hts hr room
    _ ≤ ∫ z in t, dirichlet g u z + P := by
      refine integral_mono_of_nonneg (.of_forall fun z => speed_nonneg ..)
        ((hi.add (plate.const P)).mono_set ht')
        (ae_restrict_of_ae_restrict_of_subset ht' ?_)
      filter_upwards [diff, ae_restrict_mem measurableSet_patch] with z hz zp
      exact (feeFor_bound hz (hg.2 z zp) v).trans
        (add_le_add_right (high _ (close z zp)).le _)
    _ ≤ _ := by
      unfold energy V
      rw [← smul_eq_mul, ← setIntegral_const, ← integral_add hi (plate.const _)]
      exact setIntegral_mono_set (hi.add (plate.const P))
        (.of_forall fun z => add_nonneg (dirichlet_nonneg ..) hp)
        (.of_forall ht')

private lemma bottom_eventually (ha : 0 < a.det) (he : 0 < ε) (l : Nib) :
    ∀ᶠ p : Params in 𝓝 (0, a, l), Bottom ε p.1 p.2.1 p.2.2 := by
  obtain ⟨v, hv⟩ := direction ha l
  have hfee : 0 ≤ feeFor v a := by unfold feeFor; positivity
  have hl : 0 ≤ l v := by
    rw [← sub_add_cancel (l v) (feeFor v a), ← hv]
    exact add_nonneg (by unfold level; positivity) hfee
  obtain ⟨η, hη, hη'⟩ := exists_pos_mul_lt he (l v + V)
  have hrk : ENNReal.ofReal (V - η) < volume (interior patch) := by
    rw [measure_congr interior_ae_patch]
    conv_rhs => rw [← ENNReal.ofReal_toReal isCompact_patch.measure_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff volumeReal_patch_pos).mpr (sub_lt_self _ hη)
  obtain ⟨k, hkp, hk, hk'⟩ := isOpen_interior.measurableSet.exists_lt_isCompact hrk
  have hk'' : V - η ≤ volume.real k :=
    ENNReal.ofReal_le_iff_le_toReal hk.measure_lt_top.ne |>.mp hk'.le
  obtain ⟨t, ht, hkt, htp⟩ := exists_compact_between hk isOpen_interior hkp
  obtain ⟨r, hr, room⟩ := (eventually_mem_nhdsWithin.and (eventually_room hk hkt v)).exists
  let P := feeFor v a + η
  have nearFee : ∀ᶠ b in 𝓝 a, feeFor v b < P := by
    have hc : ContinuousAt (feeFor v) a := by
      exact ContinuousAt.div (by fun_prop) ContinuousLinearMap.continuous_det.continuousAt ha.ne'
    exact hc.tendsto.eventually_lt_const (lt_add_of_pos_right _ hη)
  have rhs : Continuous (fun p : Params =>
      volume.real k * (p.2.2 v - 2 * p.1 / r) - V * P + ε) := by fun_prop
  have profit : V * level a l < volume.real k * (l v - 2 * 0 / r) - V * P + ε := by
    rw [mul_zero, zero_div, sub_zero, hv]
    unfold P
    linarith only [hη', mul_le_mul_of_nonneg_right hk'' hl]
  filter_upwards [near (l := l) nearFee,
    ((limit_level (l := l) ha).const_mul V).eventually_lt (rhs.tendsto _) profit] with p high hp
  exact bottom_of_test hk ht (hkt.trans interior_subset) htp hr room
    (add_nonneg hfee hη.le) high hp

/-! ### Upper estimate -/

private def TopReading (ε δ : ℝ) (a : Op) (l : Nib) : Prop :=
  ∀ {g : ℂ → Op}, MeshCosts.Good g → (∀ z ∈ patch, dist (g z) a ≤ δ) →
    ∀ {ι : Type} {r : ℝ}, 0 < r → ∀ x : ι → ℂ,
      (∀ i, closedBall (x i) r ⊆ interior patch) →
      (Pairwise fun i j => r ≤ dist (x i) (x j)) →
      ∃ u : ℂ → ℝ, (∃ C, LipschitzOnWith C u patch) ∧
        EqOn u l (patch \ interior patch) ∧
        (∀ i, ∀ z ∈ closedBall (x i) (δ*r), u z = l (x i)) ∧
        energy g u patch ≤ V * level a l + ε

private lemma extend (P : ℂ → ℝ → Prop) {K : ℝ≥0}
    (h : ∀ x y s t, P x s → P y t → dist s t ≤ K * dist x y) :
    ∃ f : ℂ → ℝ, LipschitzWith K f ∧ ∀ x s, P x s → f x = s := by
  let F (x) := Classical.epsilon (P x)
  let A := {x | ∃ s, P x s}
  have hF {x} (hx : x ∈ A) : P x (F x) := Classical.epsilon_spec hx
  have : LipschitzOnWith K F A :=
    .of_dist_le_mul fun _ hx _ hy => h _ _ _ _ (hF hx) (hF hy)
  obtain ⟨f, hf, eq⟩ := this.extend_real
  refine ⟨f, hf, fun x s hs => ?_⟩
  have hx : x ∈ A := ⟨_, hs⟩
  rw [← eq hx]
  simpa using h _ _ _ _ (hF hx) hs

private lemma flattened (ha : 0 < a.det)
    (hδ : 0 ≤ δ) {K : ℝ≥0}
    (hK : ‖l.comp a.inverse‖ ≤ K * (1 - ‖a‖ * 2 * δ * ‖a.inverse‖))
    {ι : Type} {r : ℝ} (c : ι → ℂ)
    (hc : ∀ i, closedBall (c i) r ⊆ interior patch)
    (sep : Pairwise fun i j => r ≤ dist (c i) (c j)) :
    ∃ f : ℂ → ℝ, LipschitzWith K f ∧
      EqOn (f ∘ a) l (patch \ interior patch) ∧
      (∀ i, ∀ z ∈ closedBall (c i) (δ*r), f (a z) = l (c i)) := by
  let R (x z : ℂ) :=
    (x ∉ interior patch ∧ z = x) ∨ (∃ i, x = c i ∧ dist z x ≤ δ * r)
  let P (p : ℂ) (s : ℝ) :=
    ∃ x z, R x z ∧ p = a z ∧ s = l x
  suffices ∃ f, LipschitzWith K f ∧ ∀ p s, P p s → f p = s by
    obtain ⟨f, hf, eq⟩ := this
    exact ⟨f, hf, fun x hx => eq _ _ ⟨x, x, Or.inl ⟨hx.2, rfl⟩, rfl, rfl⟩,
      fun i z hz => eq _ _ ⟨_, _, Or.inr ⟨i, rfl, hz⟩, rfl, rfl⟩⟩
  have drift {x z y w : ℂ} (hx : R x z) (hy : R y w) (hne : x ≠ y) :
      dist (a z) (a x) ≤ ‖a‖ * δ * ‖a.inverse‖ * dist (a x) (a y) := by
    rcases hx with ⟨_, rfl⟩ | ⟨i, rfl, hx⟩
    · rw [dist_self]; positivity
    have hr : r ≤ dist (c i) y := by
      rcases hy with ⟨hy, _⟩ | ⟨j, rfl, _⟩
      · rw [dist_comm]
        exact le_of_not_gt fun h => hy (hc i (mem_closedBall.mpr h.le))
      · exact sep (fun he => hne (congrArg c he))
    have hi := a.inverse.lipschitzWith.dist_le_mul (a (c i)) (a y)
    rw [(Op.isInvertible ha.ne').inverse_apply_self,
      (Op.isInvertible ha.ne').inverse_apply_self, coe_nnnorm] at hi
    apply (a.lipschitzWith.dist_le_mul z (c i)).trans
    rw [mul_assoc, mul_assoc, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left
      (hx.trans (mul_le_mul_of_nonneg_left (hr.trans hi) hδ)) (norm_nonneg _)
  apply extend
  rintro _ _ _ _ ⟨x, z, hx, rfl, rfl⟩ ⟨y, w, hy, rfl, rfl⟩
  by_cases hne : x = y
  · rw [hne, dist_self]; positivity
  have hi := (l.comp a.inverse).lipschitzWith.dist_le_mul (a x) (a y)
  simp only [ContinuousLinearMap.comp_apply, (Op.isInvertible ha.ne').inverse_apply_self,
    coe_nnnorm] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_right hK dist_nonneg).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  have d₁ := drift hx hy hne
  have d₂ := drift hy hx (Ne.symm hne)
  rw [dist_comm] at d₁
  rw [dist_comm (a y) (a x)] at d₂
  linarith only [d₁, d₂, dist_triangle4 (a x) (a z) (a w) (a y)]

private def charge (a : Op) (K : ℝ) (b : Op) :=
  (K * ‖a.comp b.inverse‖) ^ 2 / 2 * |b.det|

private lemma energy_cap (a : Op) {f : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {g : ℂ → Op} (hg : MeshCosts.Good g)
    {P : ℝ} (hp : ∀ z ∈ patch, charge a K (g z) ≤ P) :
    energy g (f ∘ a) patch ≤ V * P := by
  unfold energy V
  rw [← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_of_nonneg (.of_forall fun _ => dirichlet_nonneg ..) (plate.const P)
  filter_upwards [ae_restrict_mem measurableSet_patch,
    MetricVelocity.ae_differentiableAt plate.inner (locally_of_lipschitzOnWith
      (hf.comp a.lipschitzWith).lipschitzOnWith)] with z hz hu
  apply le_trans _ (hp z hz)
  have h :
      ‖(fderiv ℝ (f ∘ a) z).comp (g z).inverse‖ ≤ K * ‖a.comp (g z).inverse‖ := by
    have he := (Op.isInvertible (hg.2 z hz).ne').inverse_apply_self z
    have dh : HasFDerivAt (f ∘ a) (fderiv ℝ (f ∘ a) z) ((g z).inverse (g z z)) :=
      by rw [he]; exact hu.hasFDerivAt
    rw [← (dh.comp _ ((g z).inverse.hasFDerivAt)).fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hf.comp (a.comp (g z).inverse).lipschitzWith)
  rw [dirichlet_real hu, charge]
  gcongr

private lemma top_eventually (ha : 0 < a.det) (he : 0 < ε) (l : Nib) :
    ∀ᶠ p : Params in 𝓝 (0, a, l), 0 < p.1 → TopReading ε p.1 p.2.1 p.2.2 := by
  obtain ⟨η, hη, hη'⟩ := exists_pos_mul_lt he V
  let P := level a l + η
  have h : Continuous (fun k => charge a k a) := by unfold charge; fun_prop
  have hp : charge a ‖l.comp a.inverse‖ a < P := by
    rw [charge, show a.comp a.inverse = 1 from Op.mul_inverse_self ha.ne', norm_one, mul_one]
    exact lt_add_of_pos_right _ hη
  obtain ⟨y, hy, hy'⟩ := (frequently_gt_nhds _ |>.and_eventually
    ((h.tendsto _).eventually_lt_const hp)).exists
  let K : ℝ≥0 := ⟨y, (norm_nonneg _).trans hy.le⟩
  have hP : ∀ᶠ b in 𝓝 a, charge a K b < P := by
    have hc : ContinuousAt (charge a K) a :=
      (((continuousAt_const.mul (continuousAt_const.clm_comp
        (Op.continuousAt_inverse ha.ne')).norm).pow 2).div_const _).mul
          ContinuousLinearMap.continuous_det.abs.continuousAt
    exact hc.tendsto.eventually_lt_const hy'
  have stable : ∀ᶠ p : Params in 𝓝 (0, a, l),
      ‖p.2.2.comp a.inverse‖ < K * (1 - ‖a‖ * 2 * p.1 * ‖a.inverse‖) := by
    have hl : Continuous (fun p : Params => ‖p.2.2.comp a.inverse‖) := by fun_prop
    have hr : Continuous (fun p : Params =>
        (K : ℝ) * (1 - ‖a‖ * 2 * p.1 * ‖a.inverse‖)) := by fun_prop
    exact (hl.tendsto _).eventually_lt (hr.tendsto _) (by simpa using! hy)
  have cost : ∀ᶠ p : Params in 𝓝 (0, a, l), V * P < V * level p.2.1 p.2.2 + ε :=
    (((limit_level ha).const_mul _).add_const _).eventually_const_lt
      (by unfold P; linarith only [hη'])
  filter_upwards [near hP, stable, cost] with p hp hK hcost hδ
  intro g hg close ι r _ c hc sep
  obtain ⟨f, hf, bdry, filled⟩ := flattened ha hδ.le hK.le c hc sep
  exact ⟨_, ⟨_, (hf.comp a.lipschitzWith).lipschitzOnWith⟩, bdry, filled,
    (energy_cap a hf hg (fun z hz => (hp _ (close z hz)).le)).trans hcost.le⟩

/-! ### Simultaneous uniform estimates -/

public theorem ScalarFaces.of_prerequisites : ScalarFaces where
  estimate L {ε} he {D} hd hp := by
    have ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ D ×ˢ closedBall (0 : Nib) L,
        Bottom ε δ p.1 p.2 ∧ (0 < δ → TopReading ε δ p.1 p.2) :=
      (hd.prod (isCompact_closedBall ..)).eventually_forall_of_forall_eventually
        fun p h => (bottom_eventually (hp p.1 h.1) he p.2).and
          (top_eventually (hp p.1 h.1) he p.2)
    obtain ⟨δ, hδ, h⟩ := ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨δ, hδ, fun a ha _ hg close l hl => ?_⟩
    obtain ⟨lo, hi⟩ := h (a, l) ⟨ha, mem_closedBall_zero_iff.mpr hl⟩
    exact ⟨fun u _ => lo hg close u, fun {_} _ {_} => hi hδ.1 hg close⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
