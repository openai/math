module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Glue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Fast approximation near most grid points

Discard a small fixed fraction. The resulting polynomial approximation
has exponential accuracy and linear log-cost, uniform on complex balls
of fixed radius, at all sufficiently fine grids. We combine split compact
approximation with volume inner regularity and simple packing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open Set Metric Filter MeasureTheory
open scoped Topology

namespace GridApprox

variable {ι J : Type*} {n : ℕ}

/-- Real to complex. -/
def incl (x : ι → ℝ) : ι → ℂ := fun i => x i

@[simp] lemma incl_apply (x : ι → ℝ) (i) : incl x i = x i := rfl

/-- Complex standard representatives divided by n. -/
def point (y : ι → ZMod n) : ι → ℂ :=
  incl (fun i => ((y i).val : ℝ) / n)

@[simp] lemma point_apply (y : ι → ZMod n) (i) : point y i = (y i).val / (n : ℂ) := by
  simp [point]

variable [Fintype ι]


omit [Fintype ι] in
lemma continuous_incl : Continuous (incl (ι := ι)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

/-- Open unit cube. -/
def cube (ι : Type*) : Set (ι → ℝ) := univ.pi (fun _ => Ioo 0 1)

lemma volume_cube : volume (cube ι) = 1 := by simp [cube, volume_pi_pi]

lemma measurable_cube : MeasurableSet (cube ι) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private def cell (y : ι → ZMod n) : Set (ι → ℝ) :=
  univ.pi (fun i => Ioo ((y i).val / (n : ℝ)) (((y i).val + 1) / n))

private lemma volume_cell (y : ι → ZMod n) :
    volume (cell y) = ENNReal.ofReal (1/(n : ℝ)) ^ Fintype.card ι := by
  simp [cell,volume_pi_pi,add_div]

section
variable [hn : NeZero n]
include hn

omit [Fintype ι] in
private lemma cell_subset (y : ι → ZMod n) : cell y ⊆ cube ι := by
  intro x hx i hi
  obtain ⟨hl,hu⟩ := hx i hi
  refine ⟨lt_of_le_of_lt (by positivity) hl, hu.trans_le ?_⟩
  have np := NeZero.pos n
  rw [div_le_one (by positivity)]
  exact_mod_cast (y i).val_lt


omit [Fintype ι] in
private lemma cell_index (y : ι → ZMod n) {x} (hx : x ∈ cell y) (i) :
    ⌊x i * n⌋₊ = (y i).val := by
  have np : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨hl,hu⟩ := hx i trivial
  exact Nat.floor_eq_on_Ico _ _ ⟨((div_lt_iff₀ np).mp hl).le, (lt_div_iff₀ np).mp hu⟩

omit hn in
private lemma cell_dist (y : ι → ZMod n) {x} (hx : x ∈ cell y) :
    dist (incl x) (point y) ≤ 1 / n := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  obtain ⟨hl,hu⟩ := hx i trivial
  rw [point, incl_apply, incl_apply, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hl)]
  rw [add_div] at hu
  linarith


private lemma count (K : Set (ι → ℝ)) {η : ℝ} (hη : 0 < η)
    (hk : volume (cube ι \ K) ≤ ENNReal.ofReal η)
    (s : Set (ι → ZMod n))
    (hs : ∀ y, ∀ x ∈ K, dist (incl x) (point y) ≤ 1/n → y ∉ s) :
    (s.ncard : ℝ) ≤ η * Nat.card (ι → ZMod n) := by
  classical
  have sub : (⋃ y : s, cell y.val) ⊆ cube ι \ K :=
    iUnion_subset fun y _ hx => ⟨cell_subset _ hx,
      fun hxk => hs _ _ hxk (cell_dist _ hx) y.property⟩
  have pair : Pairwise (Function.onFun Disjoint (fun y : s => cell y.val)) := by
    intro y w h
    exact disjoint_left.mpr fun _ hx hw =>
      h (Subtype.ext (funext fun i =>
        ZMod.val_injective _ ((cell_index _ hx i).symm.trans (cell_index _ hw i))))
  have le := (measure_mono (μ := volume) sub).trans hk
  rw [measure_iUnion pair (fun _ => MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)),
    tsum_fintype] at le
  simp_rw [volume_cell] at le
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, nsmul_eq_mul, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff hη.le, div_pow, one_pow, ← mul_div_assoc, mul_one] at le

  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  have np := NeZero.pos n
  exact (div_le_iff₀ (by positivity)).mp le

end


/-! ### Hyperplane avoidance -/

open MvPolynomial

private lemma measurable_core {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {S : Set A} (h : S ∈ ae μ) :
    ∃ T ⊆ S, MeasurableSet T ∧ T ∈ ae μ := by
  obtain ⟨u,hu,hm,h0⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp h)
  exact ⟨uᶜ, compl_subset_comm.mp hu, hm.compl, mem_ae_iff.mpr (by simpa)⟩

private def score (p : MvPolynomial J ℂ) (v : J → ℂ) := (eval v p).re

private lemma continuous_score (p : MvPolynomial J ℂ) : Continuous (score p) :=
  Complex.continuous_re.comp p.continuous_eval

variable [Fintype J]

private lemma separating {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    (f : A → J → ℂ) (hf : AEMeasurable f μ) :
    ∃ S ∈ ae μ, ∀ a b : J → ℂ, a ≠ b →
      ∃ p, score p a < 0 ∧ 0 < score p b ∧ ∀ x ∈ S, score p (f x) ≠ 0 := by
  let P := {p : MvPolynomial J ℂ // ∀ᵐ x ∂μ, score p (f x) ≠ 0}
  let U (p : P) := (score p.val ⁻¹' Iio 0) ×ˢ (score p.val ⁻¹' Ioi 0)

  have ou (p) : IsOpen (U p) :=
    (isOpen_Iio.preimage (continuous_score _)).prod (isOpen_Ioi.preimage (continuous_score _))
  have cover : (diagonal (J → ℂ))ᶜ ⊆ ⋃ p, U p := by
    rintro ⟨a,b⟩ (hne : a ≠ b)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    let q := C ((b i - a i)⁻¹) * (X i - C (a i))
    have ct := Measure.countable_meas_level_set_pos₀
      ((continuous_score q).measurable.comp_aemeasurable hf).nullMeasurable
    have ha : ∀ᵐ t : ℝ ∂volume, ¬0 < μ {x | score q (f x) = t} := by
      simpa only [ae_iff, not_not, Function.comp_apply] using ct.measure_zero volume
    obtain ⟨t,ht,ht0,ht1⟩ := (Measure.dense_of_ae ha).exists_between zero_lt_one
    let p := q - C (t : ℂ)
    have eq (v) : score p v = score q v - t := by simp [p,score]
    have hp : ∀ᵐ x ∂μ, score p (f x) ≠ 0 := by
      simpa only [ae_iff, not_not, eq, sub_eq_zero] using (not_lt.mp ht).antisymm bot_le
    refine mem_iUnion.mpr ⟨⟨p,hp⟩, show score p a < 0 ∧ 0 < score p b from ?_⟩
    rw [eq,eq]
    have nz : b i - a i ≠ 0 := sub_ne_zero.mpr hi.symm
    simp [score,q,nz,ht0,ht1]

  obtain ⟨r,hr,hc⟩ := IsLindelof.of_coe.elim_countable_subcover U ou cover
  refine ⟨{x | ∀ p ∈ r, score p.val (f x) ≠ 0},
    (ae_ball_iff hr).mpr (fun p _ => p.property), fun a b hab => ?_⟩
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (hc (a := (a,b)) hab)
  exact ⟨p.val,h.1,h.2, fun _ hx => hx p hp⟩


/-- Volume restricted to the open cube. -/
abbrev vol (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := volume.restrict (cube ι)

lemma ae_cube : ∀ᵐ x ∂vol ι, x ∈ cube ι := ae_restrict_mem measurable_cube

private lemma split_compact (S : Set (ι → ℝ)) (hs : S ∈ ae (vol ι))
    (z : (ι → ℂ) → J → ℂ)
    (hc : ∀ x ∈ S, ContinuousAt z (incl x))
    (hi : InjOn z (incl '' S)) {η : ℝ} (hη : 0 < η) :
    ∃ K ⊆ S, IsCompact K ∧ volume (cube ι \ K) ≤ ENNReal.ofReal η ∧
      SplitCompact z (incl '' K) := by
  have hm : AEMeasurable (z ∘ incl) (vol ι) := by
    obtain ⟨T,ts,mt,ht⟩ := measurable_core hs
    have ct : ContinuousOn (z ∘ incl) T := fun x hx =>
      ((hc x (ts hx)).comp continuous_incl.continuousAt).continuousWithinAt
    rw [← Measure.restrict_eq_self_of_ae_mem ht]
    exact ct.aemeasurable mt
  obtain ⟨U,hu,sep⟩ := separating _ hm
  obtain ⟨T,ts,mt,ht⟩ := measurable_core (inter_mem hs hu)
  have fin : vol ι T ≠ ⊤ := by
    rw [Measure.restrict_apply' measurable_cube]
    exact ne_top_of_le_ne_top (by rw [volume_cube]; simp) (measure_mono inter_subset_right)

  obtain ⟨K,kt,hK,hvol⟩ := mt.exists_isCompact_sdiff_lt fin
    (ENNReal.ofReal_pos.mpr hη).ne'
  have ks : K ⊆ S := fun _ hx => (ts (kt hx)).1
  refine ⟨K,ks,hK, ?_, fun a ha b hb hab => ?_⟩
  · have eq : volume (cube ι \ K) = vol ι Kᶜ := by
      rw [Measure.restrict_apply' measurable_cube, inter_comm]; rfl
    rw [eq]
    exact le_trans (measure_mono_ae (by filter_upwards [ht] with x hx; exact fun h => ⟨hx,h⟩)) hvol.le
  · obtain ⟨p,hpa,hpb,hp⟩ := sep _ _
      (hi.ne (image_mono ks ha) (image_mono ks hb) hab)
    refine ⟨p,hpa,hpb, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hp x (ts (kt hx)).2


/-! ### Approximation on grid -/

/-- Fast approximation with fixed neighborhoods on most of the grid.

`R` is any auxiliary requirement between center and neighboring point,
holding on neighborhoods (used for cut walls). The set `S` is a full
measure set in the real cube. -/
theorem fast (S : Set (ι → ℝ)) (hs : S ∈ ae (vol ι))
    (z : (ι → ℂ) → J → ℂ) (hi : InjOn z (incl '' S))
    (F : ℝ → Set ((ι → ℂ) → ℂ))
    (R : (ι → ℂ) → (ι → ℂ) → Prop)
    (hl : ∀ x ∈ incl '' S, AnalyticAt ℂ z x ∧ Function.Injective (fderiv ℂ z x) ∧
      AnalyticBoundedAt F x ∧ ∀ᶠ v in 𝓝 (x,x), R v.1 v.2)
    {η : ℝ} (hη : 0 < η) :
    ∃ t B δ, FastApprox z F t ∧ 1 ≤ B ∧ (∀ x ∈ t, ‖z x‖ ≤ B) ∧ 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : Set (ι → ZMod n),
        (sᶜ.ncard : ℝ) ≤ η * Nat.card (ι → ZMod n) ∧
        ∀ y ∈ s, ∀ w ∈ ball (point y) δ, w ∈ t ∧ R (point y) w := by
  have hc (x) (hx : x ∈ incl '' S) := (hl x hx).1.continuousAt
  obtain ⟨K,ks,hK,hvol,split⟩ := split_compact S hs z
    (fun x hx => hc _ ⟨x,hx,rfl⟩) hi hη

  have ck (x) (hx : x ∈ incl '' K) := hc x (image_mono ks hx)
  have lk (x) (hx : x ∈ incl '' K) := hl x (image_mono ks hx)
  have compact := hK.image continuous_incl
  obtain ⟨u,hu,hf⟩ := FastApprox.near compact split ck
    (fun x hx => (lk x hx).2.2.1.fast (lk x hx).1 (lk x hx).2.1)
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn
    (fun x hx => (ck x hx).continuousWithinAt)
  let B := max C 0 + 1
  let t := u ∩ {x | ‖z x‖ < B}
  have ht (x) (hx : x ∈ incl '' K) : t ∈ 𝓝 x :=
    inter_mem (mem_nhdsSet_iff_forall.mp hu x hx)
      ((ck x hx).norm.eventually (gt_mem_nhds
        (show ‖z x‖ < B by unfold B; linarith [hC x hx, le_max_left C 0])))
  let U := {v : (ι → ℂ) × (ι → ℂ) | v.2 ∈ t ∧ R v.1 v.2}
  have sub : (fun x => (x,x)) '' (incl '' K) ⊆ interior U := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr
      (inter_mem (continuous_snd.continuousAt (ht x hx)) (lk x hx).2.2.2)
  obtain ⟨r,hr,hsub⟩ := (compact.image (continuous_id.prodMk continuous_id))
    |>.exists_thickening_subset_open isOpen_interior sub

  refine ⟨t,B,r/2,hf.mono inter_subset_left, by unfold B; linarith [le_max_right C 0],
    fun _ hx => hx.2.le, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hr))] with n hn hn'
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨{y | ∃ x ∈ K, dist (point y) (incl x) < r/2}, count K hη hvol _ ?_, ?_⟩
  · intro y x hx hd h
    exact h ⟨x,hx,by rw [dist_comm]; exact hd.trans_lt hn'⟩
  · rintro y ⟨x,hx,hd⟩ w hw
    change (point y,w) ∈ U
    apply interior_subset
    apply hsub
    apply mem_thickening_iff.mpr
    refine ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (hd.trans (by linarith))
      ((dist_triangle w (point y) (incl x)).trans_lt (by linarith [mem_ball.mp hw]))


/-! ### Full measure tests by lines -/

private lemma countable_compl (s : Set ℂ) (hne : s.Nonempty)
    (h : ∀ z ∈ closure s, s ∈ 𝓝[≠] z) : sᶜ.Countable := by
  have o : IsOpen (closure s) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hy := eventually_nhdsWithin_iff.mp (h z hz)
    filter_upwards [hy] with w hw
    by_cases he : w = z
    · exact he.symm ▸ hz
    exact subset_closure (hw he)
  have eq : closure s = univ :=
    IsClopen.eq_univ ⟨isClosed_closure,o⟩ (hne.mono subset_closure)
  apply IsLindelof.of_coe.countable_of_isDiscrete
  apply isDiscrete_iff_nhdsNE.mpr
  intro x _
  rw [inf_principal_eq_bot, compl_compl]
  exact h x (by rw [eq]; trivial)


/-- A set meeting each complex line with isolated local exceptions
(at points in the closure along the line) has full real measure,
provided it is open and nonempty. -/
lemma ae_of_lines (S : Set (ι → ℂ)) (hmeas : IsOpen S) (hne : S.Nonempty)
    (h : ∀ a b : ι → ℂ, ∀ z : ℂ, (∃ᶠ w in 𝓝 z, a + w • b ∈ S) →
      ∀ᶠ w in 𝓝[≠] z, a + w • b ∈ S) :
    ∀ᵐ x ∂volume, incl x ∈ S := by
  have line (a b : ι → ℝ) (z : ℂ) (hz : incl a + z • incl b ∈ S) :
      ∀ᵐ t : ℝ ∂volume, incl (a + t • b) ∈ S := by
    have ct : {z : ℂ | incl a + z • incl b ∈ S}ᶜ.Countable :=
      countable_compl _ ⟨z,hz⟩ (fun w hw => h _ _ w (mem_closure_iff_frequently.mp hw))
    have hh : ∀ᵐ t : ℝ ∂volume, incl a + (t : ℂ) • incl b ∈ S :=
      ae_iff.mpr ((ct.preimage Complex.ofReal_injective).measure_zero volume)
    filter_upwards [hh] with t ht
    have e : incl (a + t • b) = incl a + (t : ℂ) • incl b := by ext i; simp
    rwa [e]

  obtain ⟨a,ha⟩ : ∃ a : ι → ℝ, incl a ∈ S := by
    obtain ⟨v,hv⟩ := hne
    have e : incl (fun i => (v i).re) + Complex.I • incl (fun i => (v i).im) = v := by
      funext i; simp [mul_comm Complex.I]
    obtain ⟨t,ht⟩ := (line _ _ _ (e.symm ▸ hv)).exists
    exact ⟨_,ht⟩
  -- Fubini trick as in MumfordTate.KZ.SAMeasure
  have hh : ∀ᵐ t : ℝ ∂volume, ∀ᵐ b ∂volume, incl (a + t • b) ∈ S := by
    rw [Measure.ae_ae_comm]
    · exact Eventually.of_forall fun b => line a b 0 (by simpa)
    · exact hmeas.measurableSet.preimage (continuous_incl.comp
        (continuous_const.add (continuous_fst.smul continuous_snd))).measurable
  have nz : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,ht,ht'⟩ := (nz.and hh).exists
  have hm := (volume.quasiMeasurePreserving_smul (inv_ne_zero ht)).comp
    (measurePreserving_add_left volume (-a)).quasiMeasurePreserving
  simpa only [Function.comp_apply, smul_inv_smul₀ ht, add_neg_cancel_left] using hm.ae ht'

end GridApprox
end OAI.NumberTheory.Transcendence.Exponential.Transport
