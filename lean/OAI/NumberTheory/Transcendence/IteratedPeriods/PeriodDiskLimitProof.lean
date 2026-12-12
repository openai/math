module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.NilpotentOrbitLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison

/-!
# Limits of polarized period disks

Compare the Hodge lengths in the original period map and in the limiting
nilpotent orbit. The growth criterion gives containment in the limit
filtrations. The limits also vary horizontally in holomorphic families.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix Asymptotics Filter MumfordTate.Spec
open NormedSpace (exp)
open Complex (I)
open scoped Topology Matrix.Norms.Operator ComplexOrder

open BoundaryDisk

local notation "high" => highIm

variable {n : Type} [DecidableEq n] [Fintype n]
    {B : Pairing n} {m : ℤ} {T N : Mat n} {F : Fil n} {f : ℂ → Fil n} {r C : ℝ}

lemma ConvergesByGauges.tendsto_projector {α : Type} {l : Filter α} {a : α → Fil n} (h : ConvergesByGauges l a F)
    (hp : B.Positive F) (p : ℤ) :
    Tendsto (fun t => B.P (a t) p) l (𝓝 (B.P F p)) := by
  have ti : Tendsto (fun g : Mat n => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using! (mat_inv_analytic (isUnit_one (M := Mat n))).continuousAt.tendsto
  have cont : Tendsto (fun g : Mat n => g * B.P F p * g⁻¹) (𝓝 1) (𝓝 (B.P F p)) := by
    simpa using (tendsto_id.mul_const (B.P F p)).mul ti
  intro U hu
  obtain ⟨g,tg,e⟩ := h
  change ∀ᶠ t in l, B.P (a t) p ∈ U
  filter_upwards [e,tg.eventually (hp.near_isom (cont hu))] with t et ht
  obtain ⟨b,hb,iso,eq⟩ := ht
  rw [et, ← eq, ← mul_one (B.P _ _), ← mat_mul_inv iso.isUnit,
    ← mul_assoc, hp.P_push iso]
  exact hb

lemma UniformPeriodBound.antipodal (c : UniformPeriodBound B m T C) (h : IsPolarizedPeriodDisk B m T r f)
    (z : ℂ) (hz : r + C < z.im) :
    Antipodal B m (monodromyShift (logarithm T) z (limitFlag T f)) := by
  have hp := (c.orbit_bounds h z hz).1
  apply Antipodal.of_projector_limit hp ((h.hasUntwistedLimit.shift z).tendsto_projector hp)
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (max r z.im))] with w hw
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hw
  exact (h.pure w h₁).push_exp h.isSkew_logarithm (entrywiseConj_eq_of_rational h.isRationalPoint_logarithm) _ (c.shifted_positive h z hz w h₂.le)

lemma lowers_limitFlag (h : IsPolarizedPeriodDisk B m T r f) : Lowers (logarithm T) (limitFlag T f) :=
  let ⟨_,hd⟩ := h.quasiUnipotent
  (h.extend_limitFlag hd).1

lemma shiftedNilpotentOrbit (c : UniformPeriodBound B m T C) (h : IsPolarizedPeriodDisk B m T r f) (a : ℂ) :
    SingleOrbit B m (logarithm T) (monodromyShift (logarithm T) a (limitFlag T f)) (r+C-a.im) := by
  refine SingleOrbit.of (logarithm_nil _) h.isSkew_logarithm h.isRationalPoint_logarithm
    ((lowers_limitFlag h).push_of_commute ((Commute.refl _).smul_right _).exp_right) ?_
  intro y hy
  rw [← monodromyShift, ← monodromyShift_add]
  exact c.antipodal h _ (by simpa using sub_lt_iff_lt_add.mp hy)

lemma subspaces_le_limit_of_approximation (hc : RayControl) (c : UniformPeriodBound B m T C) (h : IsPolarizedPeriodDisk B m T r f)
    {k : Type} [Fintype k] {W G : Fil k} {J : Matrix n k ℂ} {a : ℂ}
    (reach : ApproachesByHodgeLength B m T (fun w => f (w+a)) W G J) :
    (∀ p, (G p).map J.mulVecLin ≤ limitFlag T f p) ∧
    ∀ j, (W j).map J.mulVecLin ≤ mw (logarithm T) (j-m) := by
  let z (t : ℝ) := ↑t*I+a
  let g (t : ℝ) := monodromyShift (logarithm T) (z t) (limitFlag T f)
  have tz : Tendsto z atTop high :=
    tendsto_comap_iff.mpr (by simpa [Function.comp_def,z] using
      tendsto_atTop_add_const_right _ a.im tendsto_id)
  have hi := tz.eventually (tendsto_comap.eventually (eventually_gt_atTop (r+C)))
  have hp : ∀ᶠ t in atTop, B.Positive (g t) :=
    hi.mono fun _ ht => (c.orbit_bounds h _ ht).1
  have comp : ∀ᶠ t in atTop, ∀ v, B.lengthSq (g t) v ≤ 2 * B.lengthSq (f (z t)) v :=
    hi.mono fun _ ht => (c.orbit_bounds h _ ht).2
  have criterion j v :
      v ∈ mw (logarithm T) j ↔ (fun t => B.lengthSq (g t) v) =O[atTop] fun t => t ^ j := by
    simp only [g, z, monodromyShift_add]
    exact (shiftedNilpotentOrbit c h a).criterion j v
  constructor
  · obtain ⟨M,_,e⟩ := (shiftedNilpotentOrbit c h a).mhs hc
    obtain ⟨j,top⟩ := M.opposed.topW
    rw [e] at top
    let N := (-I) • logarithm T
    obtain ⟨d,hd⟩ := exists_decay_rate_for_exp hp
      (fun v => (criterion (j-m) v).mp (top.ge Submodule.mem_top))
      (N := N) ((logarithm_nil _).smul _)
    rintro p _ ⟨x,hx,rfl⟩
    rw [mulVecLin_apply, ← mulVec_mem_push_iff (Matrix.isUnit_exp (a • logarithm T)),
      exp_smul_logarithm_mulVec_of_mul_eq h.quasiUnipotent reach.fixed]
    obtain ⟨v,hv⟩ := Eventually.choice (reach.approx p x hx d)
    have lim := hd (fun t => J *ᵥ x - v t) (by
      filter_upwards [comp,hv] with t cmp ht
      exact (cmp _).trans (mul_le_mul_of_nonneg_left ht.2 (by norm_num)))
    apply ((h.hasUntwistedLimit.shift a).comp tz).mem_of_tendsto
      (show Tendsto (fun t : ℝ => J *ᵥ x - exp ((t : ℂ) • N) *ᵥ (J *ᵥ x - v t))
        atTop (𝓝 (J *ᵥ x)) by simpa using lim.const_sub (J *ᵥ x))
    filter_upwards [hv] with t ht
    rw [show (t : ℂ) • N = (a-z t) • logarithm T by unfold N z; rw [smul_smul]; congr 1; ring,
      mulVec_sub, exp_smul_logarithm_mulVec_of_mul_eq h.quasiUnipotent reach.fixed, sub_sub_cancel]
    exact mulVec_mem_push _ ht.1
  · rintro j _ ⟨x,hx,rfl⟩
    obtain ⟨D,bound⟩ := reach.growth j x hx
    refine (criterion _ _).mpr (isBigO_iff.mpr ⟨2*D, ?_⟩)
    filter_upwards [comp, bound, eventually_gt_atTop 0] with t cmp b ht
    rw [Pairing.lengthSq, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), mul_assoc]
    exact (cmp _).trans (mul_le_mul_of_nonneg_left b (by norm_num))

public theorem PeriodDiskLimitTheory.of_rayControl (hc : RayControl) : PeriodDiskLimitTheory := by
  intro n _ _ B m T _ _ vert
  obtain ⟨d,hd⟩ := vert.quasiUnipotent
  obtain ⟨C,c⟩ := exists_uniformPeriodBound B m vert.quasiUnipotent
  exact ⟨{
    quasi := vert.quasiUnipotent
    skew := vert.isSkew_logarithm
    C := C
    F := limitFlag T
    extend h := ⟨d, hd, (h.extend_limitFlag hd).2⟩
    mhs h := by simpa [monodromyShift_zero] using (shiftedNilpotentOrbit c h 0).mhs hc
    lowers h := lowers_limitFlag h
    pure h := c.antipodal h
    natural h h' A u comm e := by
      apply ConvergesByGauges.unique h'.hasUntwistedLimit
      apply (ConvergesByGauges.map h.hasUntwistedLimit u).congr
      filter_upwards [e] with z eq
      rw [eq, monodromyShift, ← push_mul, (comm.smul_right _).exp_right.eq, push_mul]
    bot {r f} h p e := by
      apply bot_unique
      intro x hx
      obtain ⟨v,tv,hv⟩ := ConvergesByGauges.exists_vector_tendsto h.hasUntwistedLimit hx
      rw [Submodule.mem_bot]
      apply tendsto_nhds_unique_of_eventuallyEq tv tendsto_const_nhds
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop r), hv] with z hz h
      simpa [monodromyShift, push, e z hz] using h
    contains_after h := by
      rintro _ _ _ _ _ ⟨_,reach⟩
      exact subspaces_le_limit_of_approximation hc c h reach
    horizontal h := c.horizontal_limitFlag h
  }⟩

/-- The limit theorem for polarized period disks, using ray control for
polarized nilpotent orbits. -/
public theorem PeriodDiskLimitTheory.holds : PeriodDiskLimitTheory :=
  of_rayControl RayControl.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
