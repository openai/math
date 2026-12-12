module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Polyannulus Fourier projections

The Fourier projection of an analytic function on a polyannulus
(with parameters) is analytic, and equivariance under rotations
forces it to be a Laurent monomial, with no negative exponents in
non-punctured variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Laurent
open UnitAddTorus Set

variable {ι : Type} [Fintype ι]

def mono (m : ι → ℤ) (z : ι → ℂ) : ℂ := ∏ i, z i ^ m i

lemma mono_mul (m : ι → ℤ) (z w) :
    mono m (z * w) = mono m z * mono m w :=
  (Finset.prod_congr rfl (fun _ _ => mul_zpow ..)).trans Finset.prod_mul_distrib

@[simp] lemma mono_one (m : ι → ℤ) : mono m 1 = 1 := by simp [mono]

lemma mono_ne (m : ι → ℤ) {z} (hz : ∀ i, z i ≠ 0) : mono m z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (hz _)

lemma mono_analytic (m : ι → ℤ) (z : ι → ℂ)
    (h : ∀ i, z i = 0 → 0 ≤ m i) : AnalyticAt ℂ (mono m) z := by
  unfold mono
  refine Finset.analyticAt_fun_prod _ (fun i _ => ?_)
  have an : AnalyticAt ℂ (fun w => w i) z :=
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _
  by_cases hz : z i = 0
  · rw [← Int.toNat_of_nonneg (h i hz)]
    simp only [zpow_natCast]
    exact an.pow _
  · exact an.zpow hz

section
omit [Fintype ι]

def rot (t : UnitAddTorus ι) : ι → ℂ := fun i => AddCircle.toCircle (t i)

@[simp] lemma rot_zero : rot (0 : UnitAddTorus ι) = 1 := by
  ext i; simp [rot]

lemma rot_add (s t : UnitAddTorus ι) : rot (s+t) = rot s * rot t := by
  ext i; simp [rot, AddCircle.toCircle_add]

lemma rot_cont : Continuous (rot (ι := ι)) :=
  continuous_pi fun _ => continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (continuous_apply _))

end

lemma wave (m : ι → ℤ) (t : UnitAddTorus ι) :
    mFourier m t = mono m (rot t) := by
  simp [mFourier, mono, rot, fourier_apply, AddCircle.toCircle_zsmul]

lemma norm_wave (m : ι → ℤ) (t : UnitAddTorus ι) : ‖mFourier m t‖ = 1 := by
  simp [wave, mono, norm_prod, rot]

section Fourier
open MeasureTheory

-- As in AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma coeff_bound (f : UnitAddTorus ι → ℂ) (m : ι → ℤ) (C : ℝ)
    (h : ∀ t, ‖f t‖ ≤ C) : ‖mFourierCoeff f m‖ ≤ C := by
  unfold mFourierCoeff
  refine (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun t => ?_)).trans (by simp)
  rw [norm_smul, norm_wave, one_mul]
  exact h t

def coeffMap (m : ι → ℤ) : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ := by
  refine LinearMap.mkContinuous {
    toFun f := mFourierCoeff f m
    map_add' f g := ?_
    map_smul' c f := ?_
  } 1 (fun f => (coeff_bound _ m _ f.norm_coe_le_norm).trans (by simp))
  · simp only [mFourierCoeff, ContinuousMap.add_apply, smul_add]
    apply integral_add <;> exact Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (isClosed_tsupport _ |>.isCompact)
  · simp only [mFourierCoeff, ContinuousMap.smul_apply, RingHom.id_apply]
    simp_rw [smul_comm _ c, integral_smul]

lemma coeffMap_apply (m : ι → ℤ) (f) : coeffMap m f = mFourierCoeff f m := rfl

lemma coeff_wave (m n : ι → ℤ) : coeffMap m (mFourier n) = if m = n then 1 else 0 := by
  rw [coeffMap_apply, ← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply,
    coe_mFourierBasis]
  exact orthonormal_iff_ite.mp orthonormal_mFourier _ _

lemma coeff_add_right (f : UnitAddTorus ι → ℂ) (s) (m : ι → ℤ) :
    mFourierCoeff (fun t => f (t+s)) m = mFourierCoeff f m * mono m (rot s) := by
  unfold mFourierCoeff
  rw [← integral_add_right_eq_self (fun t => mFourier (-m) t • f t) s,
    ← integral_mul_const]
  congr 1
  funext t
  have e : mono (-m) (rot s) * mono m (rot s) = 1 := by
    rw [← wave, ← wave, ← mFourier_add, neg_add_cancel, mFourier_zero]
    rfl
  rw [wave, wave, rot_add, mono_mul, smul_eq_mul, smul_eq_mul]
  linear_combination - mono (-m) (rot t) * f (t+s) * e

end Fourier

private def orbit (w : ℂ) (t : UnitAddCircle) : ℂ := w * AddCircle.toCircle t

private lemma freq_orbit {w : ℂ} (hw : w ≠ 0) :
    ∃ᶠ z in 𝓝[≠] w, z ∈ range (orbit w) := by
  have hw₀ : w ∈ range (orbit w) := ⟨0, by simp [orbit]⟩
  have hn : (range (orbit w)).Nontrivial := by
    refine ⟨w,hw₀, -w, ?_, (neg_ne_self.mpr hw).symm⟩
    obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective (-1)
    rw [AddCircle.homeomorphCircle_apply] at ht
    exact ⟨t, by simp [orbit, ht]⟩
  exact frequently_mem_iff_neBot.mpr
    ((isPreconnected_range (continuous_const.mul
      (continuous_subtype_val.comp AddCircle.continuous_toCircle))).preperfect_of_nontrivial hn w hw₀)

/-- Polyannulus centered at zero, with a reference point. -/
structure Box (ι : Type) where
  ax : ι → Set ℂ
  isOpen_ax (i : ι) : IsOpen (ax i)
  preconnected (i : ι) : IsPreconnected (ax i)
  radial (i : ι) {z w} : z ∈ ax i → ‖z‖ = ‖w‖ → w ∈ ax i
  refPt : ι → ℂ
  ref_mem (i : ι) : refPt i ∈ ax i
  ref_ne (i : ι) : refPt i ≠ 0

namespace Box

variable (b : Box ι)

def domain : Set (ι → ℂ) := {z | ∀ i, z i ∈ b.ax i}

omit [Fintype ι] in
lemma domain_eq : b.domain = univ.pi b.ax := by ext; simp [domain]

lemma isOpen : IsOpen b.domain := by
  rw [domain_eq]; exact isOpen_set_pi finite_univ (fun _ _ => b.isOpen_ax _)

omit [Fintype ι] in
lemma mul_rot {z} (hz : z ∈ b.domain) (t) : z * rot t ∈ b.domain :=
  fun i => b.radial i (hz i) (by simp [rot])

/-- Uniqueness by extending from the reference torus, one axis at a time. -/
lemma unique {f g : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f b.domain)
    (hg : AnalyticOnNhd ℂ g b.domain)
    (h : ∀ t, f (b.refPt * rot t) = g (b.refPt * rot t)) :
    EqOn f g b.domain := by
  classical
  suffices ∀ s : Finset ι, ∀ z ∈ b.domain,
      (∀ i ∉ s, z i ∈ range (orbit (b.refPt i))) → f z = g z from
    fun z hz => this Finset.univ z hz (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ he
    choose t ht using fun i => he i (by simp)
    exact (show b.refPt * rot t = z from funext ht) ▸ h t
  | @insert i s _ ih =>
    intro z hz he

    have an : AnalyticOnNhd ℂ (update z i) (b.ax i) := by
      refine fun _ _ => AnalyticAt.pi (fun j => ?_)
      by_cases hj : j = i
      · subst j; simp only [update_self]; exact analyticAt_id
      · simp only [update_of_ne hj]; exact analyticAt_const
    have map : MapsTo (update z i) (b.ax i) b.domain := by
      intro w hw j
      by_cases hj : j = i
      · subst j; simpa
      · simpa [hj] using hz j
    have e : EqOn (f ∘ update z i) (g ∘ update z i) (b.ax i) := by
      refine (hf.comp an map).eqOn_of_preconnected_of_frequently_eq
        (hg.comp an map) (b.preconnected i) (b.ref_mem i) ?_
      refine (freq_orbit (b.ref_ne i)).mono (fun w hw => ih _ (map ?_) ?_)
      · obtain ⟨t,rfl⟩ := hw
        exact b.radial i (b.ref_mem i) (by simp [orbit])
      · intro j hj
        by_cases hj' : j = i
        · subst j; simpa
        · simpa [hj'] using he j (by simp [hj, hj'])
    simpa using e (hz i)


/-- No negative exponents at coordinates allowing 0. -/
def Allowed (m : ι → ℤ) : Prop :=
  ∀ i, 0 ∈ b.ax i → 0 ≤ m i

lemma analytic_mono {m} (h : b.Allowed m) :
    AnalyticOnNhd ℂ (mono m) b.domain :=
  fun _ hz => mono_analytic _ _ (fun i e => h i (e ▸ hz i))

lemma of_trace {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f b.domain)
    (c : ℂ) (m : ι → ℤ)
    (h : ∀ t, f (b.refPt * rot t) = c * mono m (b.refPt * rot t)) :
    (c ≠ 0 → b.Allowed m) ∧ ∀ z ∈ b.domain, f z = c * mono m z := by
  classical
  by_cases hc : c = 0
  · subst c; simp only [zero_mul] at h ⊢
    exact ⟨fun e => (e rfl).elim, fun z hz => b.unique (g := fun _ => 0)
      hf analyticOnNhd_const h hz⟩
  suffices hm : b.Allowed m from
    ⟨fun _ => hm, fun _ hz => b.unique hf
      (analyticOnNhd_const.mul (b.analytic_mono hm)) h hz⟩
  intro i hi
  by_contra! neg
  let r j := max (-(m j)) 0
  have hr : b.Allowed r := fun _ _ => le_max_right ..
  have hs : b.Allowed (m+r) := fun j _ => by change 0 ≤ m j + max _ _; omega

  have e (z) (hz : z ∈ b.domain) : f z * mono r z = c * mono (m+r) z := by
    refine b.unique (hf.mul (b.analytic_mono hr))
      ((analyticOnNhd_const (v := c)).mul (b.analytic_mono hs)) ?_ hz
    intro t
    simp only [Pi.mul_apply, h, mono, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ =>
      (zpow_add₀ (mul_ne_zero (b.ref_ne j) (by simp [rot])) _ _).symm
  let z := update b.refPt i 0
  have hz : z ∈ b.domain := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [z]
    · simpa [z,hj] using b.ref_mem j
  have h0 : mono r z = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp only [z, update_self]
      exact zero_zpow _ (by dsimp [r]; omega))
  have hn : mono (m+r) z ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    by_cases hj : j = i
    · subst j
      rw [show (m+r) i = 0 by simp [r,neg.le], zpow_zero]
      exact one_ne_zero
    · exact zpow_ne_zero _ (by simpa [z,hj] using b.ref_ne j)
  exact mul_ne_zero hc hn (by rw [← e z hz, h0, mul_zero])

end Box

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def orbitMap (f : E × (ι → ℂ) → ℂ) (x : E × (ι → ℂ)) : C(UnitAddTorus ι, ℂ) :=
  .mkD (fun t => f (x.1, x.2 * rot t)) 0

def coeff (b : Box ι) (f : E × (ι → ℂ) → ℂ) (m : ι → ℤ) (p : E) :=
  coeffMap m (orbitMap f (p,b.refPt)) / mono m b.refPt

structure IsHol (P : Opens E) (b : Box ι) (f : E × (ι → ℂ) → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f ((P : Set E) ×ˢ b.domain)

namespace IsHol

variable {P : Opens E} {b : Box ι} {f : E × (ι → ℂ) → ℂ}
  (h : IsHol P b f) {p : E}

include h

lemma orbit_apply {x} (hp : x.1 ∈ P) (hz : x.2 ∈ b.domain) (t) :
    orbitMap f x t = f (x.1, x.2 * rot t) :=
  ContinuousMap.mkD_apply_of_continuous
    (h.analytic.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.mul rot_cont))
      (fun s => ⟨hp,b.mul_rot hz s⟩))

variable [FiniteDimensional ℂ E]


lemma orbit_analytic : AnalyticOnNhd ℂ (orbitMap f) ((P : Set E) ×ˢ b.domain) := by
  have ho := P.isOpen.prod b.isOpen
  have c : ContinuousOn (orbitMap f) ((P : Set E) ×ˢ b.domain) :=
    ContinuousMap.continuousOn_mkD_of_uncurry _ _
      (h.analytic.continuousOn.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.mul (rot_cont.comp continuous_snd))).continuousOn
        (fun _ hx => ⟨hx.1.1,b.mul_rot hx.1.2 _⟩))
  intro x hx
  rw [Analytic.analyticAt_continuousMap_iff]
  filter_upwards [ho.mem_nhds hx] with y hy
  refine ⟨c.continuousAt (ho.mem_nhds hy), fun t => ?_⟩
  have a : AnalyticAt ℂ (fun w => (w.1,w.2 * rot t)) y :=
    analyticAt_fst.prod (analyticAt_snd.mul analyticAt_const)
  refine ((h.analytic (y.1,y.2 * rot t) ⟨hy.1,b.mul_rot hy.2 t⟩).comp
    (f := fun w : E × _ => (w.1,w.2 * rot t)) a).congr ?_
  filter_upwards [ho.mem_nhds hy] with w hw
  exact (h.orbit_apply hw.1 hw.2 t).symm

lemma coeff_analytic (m) : AnalyticOnNhd ℂ (coeff b f m) P :=
  fun p hp =>
    (((coeffMap m).analyticAt _).comp
      ((h.orbit_analytic (p,b.refPt) ⟨hp,b.ref_mem⟩).comp (f := fun t => (t,b.refPt))
        (analyticAt_id.prod analyticAt_const))).div analyticAt_const
      (mono_ne m b.ref_ne)

lemma projection (m) (hp : p ∈ P) :
    (coeff b f m p ≠ 0 → b.Allowed m) ∧
    ∀ z ∈ b.domain, coeffMap m (orbitMap f (p,z)) = coeff b f m p * mono m z := by
  apply b.of_trace
  · intro z hz
    exact ((coeffMap m).analyticAt _).comp
      ((h.orbit_analytic (p,z) ⟨hp,hz⟩).comp (analyticAt_const.prod analyticAt_id))
  intro t
  have e : (orbitMap f (p,b.refPt * rot t) : UnitAddTorus ι → ℂ) =
      (fun s => orbitMap f (p,b.refPt) (s+t)) := by
    funext s
    rw [h.orbit_apply (by exact hp) (b.mul_rot b.ref_mem _),
      h.orbit_apply (by exact hp) (by exact b.ref_mem), add_comm, rot_add, mul_assoc]
  rw [coeff, mono_mul, ← mul_assoc, div_mul_cancel₀ _ (mono_ne m b.ref_ne)]
  rw [coeffMap_apply, coeffMap_apply, e]
  exact coeff_add_right _ _ _

lemma coeff_allowed (hp : p ∈ P) (m) : coeff b f m p ≠ 0 → b.Allowed m :=
  (h.projection m hp).1

lemma growth (hp : p ∈ P) {z} (hz : z ∈ b.domain) :
    ∃ C, ∀ᶠ q in 𝓝 p, ∀ m, ‖coeff b f m q * mono m z‖ ≤ C := by
  have c : ContinuousAt (fun q => orbitMap f (q,z)) p :=
    (h.orbit_analytic (p,z) ⟨hp,hz⟩).continuousAt.comp (f := fun q => (q,z))
      (continuousAt_id.prodMk_nhds continuousAt_const)

  obtain ⟨C,hC⟩ := exists_gt ‖orbitMap f (p,z)‖
  refine ⟨C, ?_⟩
  filter_upwards [P.isOpen.mem_nhds hp, c.norm.eventually (gt_mem_nhds hC)] with q hq hC'
  intro m
  rw [← (h.projection m hq).2 z hz, coeffMap_apply]
  exact (coeff_bound _ _ _ (orbitMap f (q,z)).norm_coe_le_norm).trans hC'.le

end IsHol

end QC.Laurent
end OAI.NumberTheory.Transcendence
