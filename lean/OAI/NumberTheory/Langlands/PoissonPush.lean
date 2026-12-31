module

public import OAI.NumberTheory.Langlands.SU2.PoissonTransform

/-!
# Passing the density to quotients

P2, in particular the peak lemma. We package the elementary
density formulas using a finite `Model`, so that the value at the peak at
a single positive time determines the model, and then values at that time
determine values at all times.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.SU2

open MeasureTheory.Langlands
open _root_.MeasureTheory Function

set_option backward.isDefEq.respectTransparency.types false in
/-- The three quotient types. -/
inductive Model
| trivial
| adjoint
| full
deriving DecidableEq, Fintype

namespace Model

def resolvent (r x : ℝ) := (1 - 2*r*x + r^2)⁻¹

def kernel (r x : ℝ) : Model → ℝ
  | trivial => 1
  | adjoint => (resolvent r x + resolvent r (-x)) / 2
  | full => resolvent r x

def coordinate (u : SU2) : Model → ℝ
  | trivial => 1
  | adjoint => |u.re|
  | full => u.re

variable {r x y : ℝ}

@[fun_prop]
theorem measurable_kernel (r : ℝ) (m : Model) :
    Measurable (fun x => kernel r x m) := by
  cases m <;> simp only [kernel, resolvent] <;> fun_prop

private lemma pos (hr : r ∈ Set.Ioo 0 1) (hx : x ≤ 1) : 0 < 1 - 2*r*x + r^2 := by
  nlinarith [hr.1, sq_pos_of_pos (sub_pos.mpr hr.2)]

theorem continuousAt_kernel (hr : r ∈ Set.Ioo 0 1) (hx : |x| ≤ 1) (m : Model) :
    ContinuousAt (fun t => kernel r t m) x := by
  have h : ContinuousAt (resolvent r) x :=
    ContinuousAt.inv₀ (by fun_prop) (pos hr ((le_abs_self _).trans hx)).ne'
  have h' : ContinuousAt (fun t => resolvent r (-t)) x :=
    ContinuousAt.inv₀ (by fun_prop) (pos hr ((neg_le_abs _).trans hx)).ne'
  cases m
  · exact continuousAt_const
  · exact (h.add h').div_const _
  · exact h

private lemma full_lt (hr : r ∈ Set.Ioo 0 1) (h : x < y) (hy : y ≤ 1) :
    resolvent r x < resolvent r y := by
  simp only [resolvent, ← one_div]
  apply one_div_lt_one_div_of_lt (pos hr hy)
  nlinarith [hr.1]

private lemma adj_eq (hr : r ∈ Set.Ioo 0 1) (hx : x ∈ Set.Icc 0 1) :
    kernel r x adjoint =
      (1+r^2) / ((1 - 2*r*x + r^2) * (1 - 2*r*(-x) + r^2)) := by
  have h := pos hr hx.2
  have h' := pos hr (show -x ≤ 1 by linarith [hx.1])
  rw [kernel, resolvent, resolvent]
  rw [eq_div_iff (mul_pos h h').ne', div_mul_eq_mul_div, add_mul,
    inv_mul_cancel_left₀ h.ne', mul_comm (1 - 2*r*x + r^2),
    inv_mul_cancel_left₀ h'.ne']
  ring

private lemma adj_lt (hr : r ∈ Set.Ioo 0 1) (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) :
    kernel r x adjoint < kernel r y adjoint := by
  rw [adj_eq hr ⟨hx, h.le.trans hy⟩, adj_eq hr ⟨hx.trans h.le, hy⟩]
  apply div_lt_div_of_pos_left (by positivity)
    (mul_pos (pos hr hy) (pos hr (by linarith)))
  have hr2 : 0 < r^2 := pow_pos hr.1 _
  nlinarith [mul_lt_mul_of_pos_left (show x^2 < y^2 by nlinarith) hr2]

@[simp] theorem coordinate_one (m : Model) : coordinate 1 m = 1 := by
  cases m <;> simp [coordinate]

theorem coordinate_le (u : SU2) (m : Model) : |coordinate u m| ≤ 1 := by
  cases m <;> simp [coordinate, abs_re_le]

theorem kernel_lt (hr : r ∈ Set.Ioo 0 1) (m : Model) {u v : SU2}
    (h : coordinate u m < coordinate v m) :
    kernel r (coordinate u m) m < kernel r (coordinate v m) m := by
  cases m
  · exact (lt_irrefl (1 : ℝ) h).elim
  · exact adj_lt hr (abs_nonneg _) h v.abs_re_le
  · exact full_lt hr h v.re_le

theorem peak_injective (hr : r ∈ Set.Ioo 0 1) : Injective (kernel r 1) := by
  have h₁ : kernel r 1 trivial < kernel r 1 adjoint := by
    rw [adj_eq hr ⟨zero_le_one, le_rfl⟩, kernel]
    rw [lt_div_iff₀ (mul_pos (pos hr le_rfl) (pos hr (by norm_num)))]
    have h : r^2 < 1 := by nlinarith [hr.1, hr.2]
    nlinarith [mul_lt_mul_of_pos_left h (pow_pos hr.1 2)]
  have h₂ : kernel r 1 adjoint < kernel r 1 full := by
    have := full_lt hr (show (-1 : ℝ) < 1 by norm_num) le_rfl
    rw [kernel, kernel]
    linarith
  intro a b h
  cases a <;> cases b <;> first | rfl | linarith

end Model

variable {G : Type*} [Group G] [TopologicalSpace G]

open Classical in
def model (σ : SU2 →ₜ* G) : Model :=
  if Subsingleton G then .trivial else if Injective σ then .full else .adjoint

def obs (σ : SU2 →ₜ* G) (g : G) : ℝ :=
  Model.coordinate (invFun σ g) (model σ)

variable {σ : SU2 →ₜ* G} (hσ : Surjective σ)

include hσ in
theorem ker_of_noninj (hne : ¬ Subsingleton G) (hni : ¬ Injective σ) :
    σ.ker = Subgroup.center SU2 := by
  rcases normal_trichotomy σ.ker with h | h | h
  · exact (hni ((MonoidHom.ker_eq_bot_iff σ.toMonoidHom).mp h)).elim
  · exact h
  · exfalso
    apply hne
    have he (g : G) : g = 1 := by
      obtain ⟨u, rfl⟩ := hσ g
      change u ∈ σ.ker
      rw [h]
      exact True.intro
    exact ⟨fun x y => (he x).trans (he y).symm⟩

include hσ in
theorem obs_apply (u : SU2) : obs σ (σ u) = Model.coordinate u (model σ) := by
  let v := invFun σ (σ u)
  have he : σ v = σ u := rightInverse_invFun hσ _
  change Model.coordinate v (model σ) = _
  unfold model
  split
  · rfl
  · rename_i hne
    split
    · rename_i hinj
      rw [hinj he]
    · rename_i hni
      have hk : v * u⁻¹ ∈ σ.ker := by
        change σ (v * u⁻¹) = 1
        rw [map_mul, map_inv, he, mul_inv_cancel]
      rw [ker_of_noninj hσ hne hni, mem_center_iff] at hk
      rcases hk with hk | hk
      · rw [mul_inv_eq_iff_eq_mul.mp hk, one_mul]
      · rw [mul_inv_eq_iff_eq_mul.mp hk, neg_mul, one_mul]
        simp [Model.coordinate]

theorem poissonPush_kernel (σ : SU2 →ₜ* G) (r : ℝ) (g : G) :
    poissonPush σ r g = Model.kernel r (obs σ g) (model σ) := by
  unfold obs model poissonPush
  split
  · rfl
  · dsimp only
    split
    · rfl
    · let u := invFun σ g
      change (poisson r u + poisson r (-u)) / 2 =
        (Model.resolvent r |u.re| + Model.resolvent r (-|u.re|)) / 2
      rcases le_total 0 u.re with h | h
      · rw [abs_of_nonneg h]
        rfl
      · rw [abs_of_nonpos h, neg_neg, add_comm]
        rfl

include hσ in
theorem obs_one : obs σ 1 = 1 := by
  simpa using obs_apply hσ 1

include hσ in
theorem obs_eq_one {g : G} (he : obs σ g = 1) : g = 1 := by
  obtain ⟨u, rfl⟩ := hσ g
  rw [obs_apply hσ, model] at he
  split_ifs at he with ht hi
  · exact Subsingleton.elim ..
  · rw [u.re_eq_one.mp he, map_one]
  · change u ∈ σ.ker
    rw [ker_of_noninj hσ ht hi, mem_center_iff]
    change |u.re| = 1 at he
    rcases le_total 0 u.re with h | h
    · left
      rwa [abs_of_nonneg h, re_eq_one] at he
    · right
      rwa [abs_of_nonpos h, ← re_neg, re_eq_one, neg_eq_iff_eq_neg] at he

variable {r : ℝ}

include hσ in
theorem poissonPush_one (r : ℝ) :
    poissonPush σ r 1 = Model.kernel r 1 (model σ) := by
  rw [poissonPush_kernel, obs_one hσ]

include hσ in
theorem poissonPush_peak (hr : r ∈ Set.Ioo 0 1) {g : G} (hg : g ≠ 1) :
    poissonPush σ r g < poissonPush σ r 1 := by
  rw [poissonPush_kernel, poissonPush_kernel]
  apply Model.kernel_lt hr
  change obs σ g < obs σ 1
  rw [obs_one hσ]
  exact lt_of_le_of_ne ((le_abs_self _).trans <| Model.coordinate_le ..) (mt (obs_eq_one hσ) hg)

include hσ in
theorem poissonPush_rigidity
    {H : Type*} [Group H] [TopologicalSpace H]
    {τ : SU2 →ₜ* H} (hτ : Surjective τ)
    (hr : r ∈ Set.Ioo 0 1) {g : G} {h : H}
    (hpk : poissonPush σ r 1 = poissonPush τ r 1)
    (hval : poissonPush σ r g = poissonPush τ r h)
    (s : ℝ) :
    poissonPush σ s g = poissonPush τ s h := by
  rw [poissonPush_one hσ, poissonPush_one hτ] at hpk
  have he := Model.peak_injective hr hpk
  rw [poissonPush_kernel, poissonPush_kernel, obs, obs, he] at hval ⊢
  congr 1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (Model.kernel_lt hr _ hlt).ne hval
  · exact (Model.kernel_lt hr _ hlt).ne hval.symm

omit [Group G] [TopologicalSpace G] in
theorem poissonPush_nonneg (σ : SU2 → G) (hr : 0 ≤ r) (g : G) :
    0 ≤ poissonPush σ r g := by
  unfold poissonPush
  split
  · exact zero_le_one
  · dsimp only
    split
    · exact poisson_nonneg hr _
    · exact div_nonneg (add_nonneg (poisson_nonneg hr _) (poisson_nonneg hr _)) (by norm_num)

variable [T2Space G]
include hσ

theorem continuous_obs : Continuous (obs σ) := by
  apply ((map_continuous σ).isClosedMap.isQuotientMap (map_continuous σ) hσ).continuous_iff.mpr
  rw [show obs σ ∘ σ = _ from funext (obs_apply hσ)]
  cases model σ
  · exact continuous_const
  · exact continuous_re.abs
  · exact continuous_re

theorem continuous_poissonPush (hr : r ∈ Set.Ioo 0 1) :
    Continuous (poissonPush σ r) := by
  rw [funext (poissonPush_kernel σ r)]
  exact continuous_iff_continuousAt.mpr fun g =>
    (Model.continuousAt_kernel hr (show |obs σ g| ≤ 1 from Model.coordinate_le ..) _).comp
      (continuous_obs hσ).continuousAt

variable [MeasurableSpace G] [BorelSpace G]

theorem measurable_poissonPush (r : ℝ) : Measurable (poissonPush σ r) := by
  rw [funext (poissonPush_kernel σ r)]
  exact (Model.measurable_kernel r _).comp (continuous_obs hσ).measurable

variable [CompactSpace G] [IsTopologicalGroup G]

theorem map_poissonMeasure (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (poissonMeasure r).map σ =
      (haarProb G).withDensity (fun g => ENNReal.ofReal (poissonPush σ r g)) := by
  have hme := (map_continuous σ).measurable
  by_cases ht : Subsingleton G
  · have := probability_poissonMeasure hr
    have := (Measure.isProbabilityMeasure_map_iff
        (μ := poissonMeasure r) hme.aemeasurable).mpr inferInstance
    have hp (g) : poissonPush σ r g = 1 := by simp [poissonPush, ht]
    ext s hs
    rcases s.eq_empty_or_nonempty with he | ⟨g, hg⟩
    · rw [he]; simp
    · have he : s = Set.univ := Set.eq_univ_of_forall (fun z => Subsingleton.elim g z ▸ hg)
      rw [he]
      simp [hp]
  ext s hs
  rw [withDensity_apply _ hs,
    ← (haarProb_preserving σ hσ).setLIntegral_comp_preimage hs
      (measurable_poissonPush hσ _).ennreal_ofReal,
    Measure.map_apply hme hs, poissonMeasure, withDensity_apply _ (hme hs)]
  by_cases hi : Injective σ
  · have he (u) : poissonPush σ r (σ u) = poisson r u := by
      rw [poissonPush_kernel, obs_apply hσ, model, ite_eq_right ht, ite_eq_left hi]
      rfl
    simp only [he]
  have hneg : σ (-1) = 1 := by
    change -1 ∈ σ.ker
    rw [ker_of_noninj hσ ht hi, mem_center_iff]
    exact .inr rfl
  have he (u) : poissonPush σ r (σ u) = (poisson r u + poisson r (-u)) / 2 := by
    rw [poissonPush_kernel, obs_apply hσ, model, ite_eq_right ht, ite_eq_right hi]
    simp only [Model.kernel, Model.coordinate]
    rcases le_total 0 u.re with h | h
    · rw [abs_of_nonneg h]
      rfl
    · rw [abs_of_nonpos h, neg_neg, add_comm]
      rfl
  let f u := ENNReal.ofReal (poisson r u)
  have hf : Measurable f := (measurable_poisson _).ennreal_ofReal
  have hav (u) : ENNReal.ofReal (poissonPush σ r (σ u)) =
      2⁻¹ * (f u + f (-1 * u)) := by
    rw [he, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_add (poisson_nonneg hr.1 _) (poisson_nonneg hr.1 _),
      div_eq_mul_inv, mul_comm, neg_mul, one_mul]
    norm_num [f]
  have hchange := (measurePreserving_mul_left (haarProb SU2) (-1)).setLIntegral_comp_preimage
    (hme hs) hf
  rw [show (-1 * ·) ⁻¹' (σ ⁻¹' s) = σ ⁻¹' s from Set.ext fun u => by
    simp only [Set.mem_preimage, map_mul, hneg, one_mul]] at hchange
  simp_rw [hav]
  have hme' : Measurable (fun u => f u + f (-1 * u)) := by fun_prop
  rw [lintegral_const_mul _ hme',
    lintegral_add_left hf, hchange, mul_add, mul_comm, ← div_eq_mul_inv, ENNReal.add_halves]

end OAI.NumberTheory.Langlands.SU2
