module

public import OAI.NumberTheory.Transcendence.Geo.An.HolOs
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Integrality of analytic germs and DVR for the line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Topology Filter

variable {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {n : ℕ}

/-- Local identity lemma at manifold points. -/
lemma HasDim.eventuallyEq {f g : X → ℂ} (hd : HasDim x n)
    (hf : HolAt f x) (hg : HolAt g x)
    (h : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g) : f =ᶠ[𝓝 x] g := by
  obtain ⟨e,hx⟩ := hd
  have hsym := e.map_source hx
  have hf' : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    ((e.symm.regAt_comp_iff le_rfl hsym).mpr (by rwa [e.left_inv hx])).analyticAt
  have hg' : AnalyticAt ℂ (g ∘ e.symm) (e x) :=
    ((e.symm.regAt_comp_iff le_rfl hsym).mpr (by rwa [e.left_inv hx])).analyticAt
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp
    (hf'.eventually_analyticAt.and hg'.eventually_analyticAt)
  have hn : ∀ᶠ y in 𝓝 x, e y ∈ Metric.ball (e x) r ∧ y ∈ e.source :=
    ((e.continuousAt hx).eventually (Metric.eventually_nhds_iff.mpr ⟨r,hr,fun _ h => h⟩)).and
      (e.open_source.eventually_mem hx)
  obtain ⟨y,hy,hr,hs⟩ := (h.and_eventually hn).exists
  rw [← e.left_inv hs] at hy
  have he : Set.EqOn (f ∘ e.symm) (g ∘ e.symm) (Metric.ball (e x) r) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun _ h => (ha h).1) (fun _ h => (ha h).2)
      (convex_ball _ _).isPreconnected hr
      (hy.comp_tendsto (e.symm.continuousAt (e.map_source hs)))
  filter_upwards [hn] with z hz
  simpa [e.left_inv hz.2] using he hz.1

lemma holGerm_eq_zero_iff {f : X → ℂ} (hf : HolAt f x) :
    holGerm x f = 0 ↔ ∀ᶠ y in 𝓝 x, f y = 0 := by
  rw [← map_zero (algebraMap ℂ (HolOs x)), ← holGerm_const, holGerm_eq_iff hf regAt_const]
  rfl

lemma HolOs.eq_zero_iff (a : HolOs x) :
    a = 0 ↔ ∀ᶠ y in 𝓝 x, a.rep y = 0 := by
  rw [← holGerm_eq_zero_iff a.holAt_rep, a.holGerm_rep]

lemma HasDim.isDomain_holOs (h : HasDim x n) : IsDomain (HolOs x) := by
  suffices NoZeroDivisors (HolOs x) by exact NoZeroDivisors.to_isDomain _
  constructor
  intro a b hab
  rw [a.eq_zero_iff, b.eq_zero_iff]
  have ha := a.holAt_rep
  have hb := b.holAt_rep
  have he : ∀ᶠ y in 𝓝 x, a.rep y * b.rep y = 0 := by
    apply (holGerm_eq_zero_iff (ha.mul hb)).mp
    rw [holGerm_mul ha hb, a.holGerm_rep, b.holGerm_rep, hab]
  apply or_iff_not_imp_left.mpr
  rw [not_eventually]
  intro hf
  apply h.eventuallyEq hb regAt_const
  refine (hf.and_eventually (ha.eventually.and he.eventually_nhds)).mono ?_
  rintro y ⟨hne,hy,he⟩
  filter_upwards [hy.continuousAt.eventually_ne hne, he] with z hn he
  exact (mul_eq_zero.mp he).resolve_left hn

instance [CManifold X] : IsDomain (HolOs x) :=
  (hasDim_cdim x).isDomain_holOs

lemma holGerm_pow {f : X → ℂ} (hf : HolAt f x) (n : ℕ) :
    holGerm x (fun y => f y ^ n) = holGerm x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp_rw [pow_succ]; rw [holGerm_mul (hf.pow n) hf, ih]

namespace HolOs

open HolRing

variable (z : ℂ)

/-- Local parameter at a point on the complex line. -/
def parameter : HolOs z := holGerm z (fun w => w - z)

lemma value_parameter : value (parameter z) = 0 := by
  rw [parameter, value_holGerm (regAt_id.sub regAt_const), sub_self]

lemma parameter_ne_zero : parameter z ≠ 0 := by
  intro h
  have hz := (holGerm_eq_zero_iff (regAt_id.sub regAt_const)).mp h
  obtain ⟨w,he,hne⟩ := ((hz.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).and
    self_mem_nhdsWithin).exists
  exact hne (sub_eq_zero.mp he)

variable {z}

lemma associated_pow (a : HolOs z) (ha : a ≠ 0) :
    ∃ m : ℕ, Associated (parameter z ^ m) a := by
  obtain ⟨m,g,hg,hn,he⟩ :=
    a.holAt_rep.analyticAt.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
      (mt a.eq_zero_iff.mpr ha)
  have hp : HolAt (fun w => w - z) z := regAt_id.sub regAt_const
  have hg : HolAt g z := holAt_iff.mpr hg
  have he : holGerm z _ = holGerm z (fun w => (w-z)^m * g w) :=
    holGerm_congr (f := a.rep) he
  rw [a.holGerm_rep, holGerm_mul (hp.pow m) hg, holGerm_pow hp] at he
  obtain ⟨u,hu⟩ : IsUnit (holGerm z g) := by rwa [HolRing.isUnit_iff, value_holGerm hg]
  exact ⟨m, u, by rw [hu, parameter, ← he]⟩

lemma parameter_dvd_iff (a : HolOs z) :
    parameter z ∣ a ↔ value a = 0 := by
  constructor
  · rintro ⟨_,rfl⟩
    rw [map_mul, value_parameter, zero_mul]
  · intro ha
    rcases eq_or_ne a 0 with rfl | hne
    · simp
    obtain ⟨(_|m),hm⟩ := associated_pow a hne
    · exact (isUnit_iff.mp (hm.isUnit_iff.mp (by simp)) ha).elim
    · exact (dvd_pow_self _ (Nat.succ_ne_zero m)).trans hm.dvd

lemma prime_parameter (z : ℂ) : Prime (parameter z) := by
  refine ⟨parameter_ne_zero z, fun h => isUnit_iff.mp h (value_parameter z), fun _ _ => ?_⟩
  simp [parameter_dvd_iff]

instance : IsDiscreteValuationRing (HolOs z) :=
  .ofHasUnitMulPowIrreducibleFactorization
    ⟨_, (prime_parameter z).irreducible, fun h => associated_pow _ h⟩

end HolOs

end OAI.NumberTheory.Transcendence.Analytic
