module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.UpperInterpolation

/-!
# Upper estimate and limit existence

At infinity pick small positive auxiliary charge, couple the
buffered inequality with the fee lower bound to control peaks from
below. Thus tides are well defined; the outer limit exists.

The buffered inequality passes to tides, then to zero radial slack.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

abbrev tax (_ : TensorSeries M X i d S s C) (v : RPlace) (σ : F →+* completedAt v) : ℝ :=
  s.eta d.lam C S v (σ.comp i)

include T in
theorem shallow : 0 ≤ S := fun j => (T.dep j).le

section
variable {v : RPlace} {σ : F →+* completedAt v}

theorem tax_nonneg : 0 ≤ T.tax v σ :=
  s.eta_nonneg d.lam_pos.le T.pos.le T.shallow

theorem slope_tax (j) : s.h v (σ.comp i) j ≤ T.tax v σ * S j :=
  (le_add_of_nonneg_right (by split <;> norm_num)).trans
    ((div_le_iff₀ (T.dep j)).mp (s.h_le_eta d.lam_pos.le T.pos.le T.shallow j))

theorem offset_tax {A} (ha : 0 < A) :
    (A*d.lam) * s.b v (σ.comp i) ≤ C * (A * T.tax v σ) := by
  have h : d.lam * s.b v (σ.comp i) ≤ T.tax v σ * C :=
    (div_le_iff₀ T.pos).mp (s.b_le_eta T.shallow)
  linear_combination A * h

theorem matched_margin {A} (ha : 0 < A) (hg : s.Good S A v (σ.comp i)) :
    Margin S A (matched S A) (s.h v (σ.comp i)) (min (A * T.tax v σ) (1/2)) := by
  refine ⟨le_min (mul_nonneg ha.le T.tax_nonneg) (by norm_num),
    lt_of_le_of_lt (min_le_right ..) (by norm_num), fun j => ?_⟩
  unfold matched
  field_simp
  rcases min_choice (A * T.tax v σ) (1/2) with h|h
  · rw [h]
    linear_combination A * T.slope_tax (σ := σ) j
  · rw [h]; linarith [hg j]

end

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} (r : Roof F V) {h : ℝ}

theorem peak_low (hh : d.R ≤ h) :
    ∀ᶠ l in atTop, -2*C ≤ T.peak r.bench h l := by
  let σ : F →+* completedAt none := r.bench.incl
  obtain ⟨A,ha,hs⟩ : ∃ A, 0 < A ∧ A * T.tax none σ < 1/8 :=
    ((show ∀ᶠ A : ℝ in 𝓝[>] 0, 0 < A from self_mem_nhdsWithin).and
      (((tendsto_id'.mpr nhdsWithin_le_nhds).mul_const (T.tax none σ)).eventually_lt_const
        (by norm_num))).exists
  let D := r.sheet (A*d.lam) (mul_pos ha d.lam_pos)
  have := (D.markov none D.arch).isProbabilityMeasure σ
  obtain ⟨P,hp⟩ := MeasureTheory.Measure.nonempty_support
    (MeasureTheory.IsProbabilityMeasure.ne_zero (D.law none D.arch σ))
  have hg : s.Good S A none (σ.comp i) := s.good_of_small d.lam_pos.le T.pos.le T.dep ha.le
    (hs.le.trans (by norm_num))
  have mar := T.matched_margin ha hg
  obtain ⟨Z,hZ⟩ := T.buffered r.bench Dock.air σ hh ha rfl mar
    ((min_le_left ..).trans_lt hs) (by norm_num)
    ⟨fun _ => (norm_tint ..).le, fun _ _ => norm_tint ..⟩
    (T.live σ _ (mar.safe T.dep ha) 1) ((D.kind _ _ σ).perks P hp)

  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat Z).eventually_le_const
      (show 0 < C / 4 by have := T.pos; positivity)] with l hl hz
  have main := (T.low A ha σ hg 1 P h).trans (hZ l hl)
  rw [sub_self,GrowthBudget.pit,depth_zero_left,add_zero] at main
  have off := (T.offset_tax ha (v := none) (σ := σ)).trans (mul_le_mul_of_nonneg_left hs.le T.pos.le)
  linarith only [off, hz, main, T.pos]

theorem peak_co (hh : d.R ≤ h) : atTop.IsCoboundedUnder (· ≤ ·) (T.peak r.bench h) :=
  IsBoundedUnder.isCoboundedUnder_le ⟨_, T.peak_low r hh⟩

theorem peak_ab (hh : d.R ≤ h) : atTop.IsBoundedUnder (· ≤ ·) (T.peak r.bench h) :=
  ⟨2*C, (eventually_gt_atTop 0).mono fun _ hl => T.peak_le r.bench hh hl⟩

theorem peak_seq (hh : d.R ≤ h) :
    ∃ l : ℕ → ℕ, Tendsto (fun n => T.peak r.bench h (l n)) atTop (𝓝 (T.tide r.bench h)) ∧
      Tendsto l atTop atTop :=
  exists_seq_tendsto_limsup (T.peak_co r hh) (T.peak_ab r hh)

theorem tide_low (hh : d.R ≤ h) : -2*C ≤ T.tide r.bench h := by
  obtain ⟨_,hp,hl⟩ := T.peak_seq r hh
  exact ge_of_tendsto hp (hl.eventually (T.peak_low r hh))

theorem tide_anti (hh : d.R ≤ h) {j} (hj : h ≤ j) :
    T.tide r.bench j ≤ T.tide r.bench h :=
  limsup_le_limsup ((eventually_gt_atTop 0).mono fun _ hl => T.peak_anti r.bench hh hl hj)
    (T.peak_co r (hh.trans hj)) (T.peak_ab r hh)

theorem target_le (hh : d.R ≤ h) : T.target r.bench ≤ T.tide r.bench h :=
  limsup_le_of_le (u := T.tide r.bench) (f := atTop) (IsBoundedUnder.isCoboundedUnder_le
    ⟨_, (eventually_ge_atTop _).mono fun _ hj => T.tide_low r hj⟩)
    ((eventually_ge_atTop h).mono fun _ hj => T.tide_anti r hh hj)

theorem tide_limit : Tendsto (T.tide r.bench) atTop (𝓝 (T.target r.bench)) :=
  tendsto_order.mpr ⟨fun _ ha => (eventually_ge_atTop _).mono fun _ hh =>
    ha.trans_le (T.target_le r hh),
    fun _ ha => eventually_lt_of_limsup_lt ha
      ⟨_, (eventually_ge_atTop d.R).mono fun _ hh => T.tide_anti r le_rfl hh⟩⟩

theorem target_abs : |T.target r.bench| ≤ 2*C := by
  rw [abs_le, ← neg_mul]
  refine ⟨ge_of_tendsto (T.tide_limit r)
    ((eventually_ge_atTop _).mono fun _ hh => T.tide_low r hh), ?_⟩
  exact (T.target_le r le_rfl).trans (limsup_le_of_le (T.peak_co r le_rfl)
    ((eventually_gt_atTop 0).mono fun _ hl => T.peak_le r.bench le_rfl hl))

variable {v : RPlace} {f : ValuationType} [CompleteSpace f.Top]
variable (o : Dock v f) (σ : F →+* completedAt v) {A t u : ℝ} {W : J → ℝ}

theorem pulse_upper (hh : d.R ≤ h) (ha : 0 < A) (ht : t = A*d.lam)
    (mar : Margin S A W (s.h v (σ.comp i)) u)
    {z : J → f.Top} (hz : Inside e s.m W z)
    (hn : vec ((o.port σ z).evalM T.board) ≠ 0)
    {P : Warm v t} (good : PriceBounds r.bench v σ P) :
    T.pulse o σ P z h ≤ T.tide r.bench h + 4*C*u +
      t*(s.b v (σ.comp i) + s.pit (W - matched S A)) := by
  obtain ⟨l,hp,hl⟩ := T.peak_seq r hh
  have hq : Tendsto (fun q : ℝ => q) (𝓝[>] u) (𝓝 u) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ((tendsto_const_nhds.add (hq.const_mul _)).add tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin, hq.eventually_lt_const mar.lt] with q hu hq
  change u < q at hu
  obtain ⟨D,hD⟩ := T.buffered r.bench o σ hh ha ht mar hu hq hz hn good
  refine le_trans (ge_of_tendsto
    ((((hp.const_mul (1-q)).add tendsto_const_nhds).add tendsto_const_nhds).add
      ((tendsto_const_div_atTop_nhds_zero_nat D).comp hl))
    ((hl.eventually (eventually_gt_atTop 0)).mono fun n h => hD (l n) h)) ?_
  have := mar.nonneg.trans hu.le
  linear_combination q * T.tide_low r hh

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
