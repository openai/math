module

import OAI.NumberTheory.Langlands.FRep.Basic

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Window.Windows
public import OAI.NumberTheory.Langlands.PeterWeylDual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Equidistribution from character estimates, on compact groups. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open MeasureTheory.Langlands

open Filter Topology

open _root_.MeasureTheory PNT
open scoped Classical
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- A bounded real test continuous off a Haar-null set. -/
structure Test (P : K → ℝ) : Prop where
  bounded : ∃ M, ∀ x, |P x| ≤ M
  ae : ∀ᵐ x ∂haarProb K, ContinuousAt P x

omit [TopologicalSpace.MetrizableSpace K] in
lemma Test.neg {P : K → ℝ} (h : Test P) : Test (-P) := by
  refine ⟨?_, h.ae.mono fun x hx => hx.neg⟩
  obtain ⟨M, hM⟩ := h.bounded
  exact ⟨M, by simpa⟩

local notation "μ" => haarProb K

lemma Test.minorant {P : K → ℝ} (h : Test P) :
    Integrable P μ ∧
    ∀ b < ∫ x, P x ∂μ, ∃ f : K → ℝ, Continuous f ∧ f ≤ P ∧ b < ∫ x, f x ∂μ := by
  let := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨M, hM⟩ := h.bounded
  let g (n : ℕ) (x y : K) := P y + n * dist x y
  let f (n : ℕ) (x : K) := ⨅ y, g n x y
  have g_lo (n x y) : -M ≤ g n x y :=
    (abs_le.mp (hM y)).1.trans (le_add_of_nonneg_right (by positivity))
  have fg (n x y) : f n x ≤ g n x y :=
    ciInf_le ⟨-M, by rintro _ ⟨y, rfl⟩; exact g_lo ..⟩ y
  have fp (n x) : f n x ≤ P x := by simpa [g] using fg n x x
  have co (n) : Continuous (f n) := by
    have key (x y) : f n x - f n y ≤ n * dist x y := by
      rw [sub_le_comm]
      refine le_ciInf fun z => ?_
      have := fg n x z
      unfold g at this ⊢
      nlinarith [dist_triangle x y z]
    refine (LipschitzWith.of_dist_le_mul (K := n) fun x y => ?_).continuous
    simp only [Real.dist_eq, NNReal.coe_natCast, abs_le]
    exact ⟨by rw [dist_comm]; linarith [key y x], key x y⟩
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (P x)) := by
    filter_upwards [h.ae] with x hx
    refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb =>
      Eventually.of_forall fun n => (fp n x).trans_lt hb⟩
    obtain ⟨c, hc, hc'⟩ := exists_between hb
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (hx.eventually (lt_mem_nhds hc'))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((c+M)/δ))]
      with n hn
    refine hc.trans_le (le_ciInf fun y => ?_)
    rcases lt_or_ge (dist x y) δ with hxy|hxy
    · exact (show c < P y from hδ' (by rwa [dist_comm])).le.trans
        (le_add_of_nonneg_right (by positivity))
    · unfold g
      nlinarith [(abs_le.mp (hM y)).1, (div_le_iff₀ hδ).mp hn]
  refine ⟨(integrable_const M).mono' (aestronglyMeasurable_of_tendsto_ae _
    (fun n => (co n).aestronglyMeasurable) lim) (Eventually.of_forall fun x => hM x), ?_⟩
  intro b hb
  have hlim := tendsto_integral_of_dominated_convergence _ (fun n => (co n).aestronglyMeasurable)
    (integrable_const M) (fun n => Eventually.of_forall fun x =>
      abs_le.mpr ⟨le_ciInf (g_lo n x), (fp n x).trans (abs_le.mp (hM x)).2⟩) lim
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hb).exists
  exact ⟨_, co n, fp n, hn⟩

lemma Test.minorant_center {P : K → ℝ} (h : Test P)
    (hp : ∀ g x, P (g*x*g⁻¹) = P x) {b : ℝ} (hb : b < ∫ x, P x ∂μ) :
    ∃ F : K → ℝ, Continuous F ∧ (∀ g x, F (g*x*g⁻¹) = F x) ∧
      F ≤ P ∧ b < ∫ x, F x ∂μ := by
  obtain ⟨f, hf, hp', hb⟩ := h.minorant.2 b hb
  let S (x) := (fun g => f (g*x*g⁻¹)) '' Set.univ
  have hS (x) : f x ∈ S x := ⟨1, trivial, by simp⟩
  have htop (x) : P x ∈ upperBounds (S x) := by
    rintro _ ⟨g, -, rfl⟩
    exact (hp' _).trans (hp g x).le
  have co : Continuous (fun x => sSup (S x)) :=
    isCompact_univ.continuous_sSup (by change Continuous (fun p : K×K => f _); fun_prop)
  refine ⟨_, co, fun g x => congrArg sSup ?_, fun x => csSup_le ⟨_, hS x⟩ (htop x),
    hb.trans_le (integral_mono (hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (co.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun x => le_csSup ⟨_, htop x⟩ (hS x)))⟩
  ext
  constructor
  · rintro ⟨z, -, rfl⟩
    exact ⟨z*g, trivial, by group⟩
  · rintro ⟨z, -, rfl⟩
    exact ⟨z*g⁻¹, trivial, by group⟩

lemma Test.pw {P : K → ℝ} (h : Test P) (hp : ∀ g x, P (g*x*g⁻¹) = P x)
    {b : ℝ} (hb : b < ∫ x, P x ∂μ) :
    ∃ F : K → ℂ, Continuous F ∧ F ∈ Submodule.span ℂ (Set.range FRep.char) ∧
      (∀ x, (F x).re ≤ P x) ∧ b < ∫ x, (F x).re ∂μ := by
  obtain ⟨f, hf, hc, hle, hb⟩ := h.minorant_center hp hb
  obtain ⟨ε, he, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ b < (∫ x, f x ∂μ)-2*ε :=
    ⟨((∫ x, f x ∂μ)-b)/4, by linarith, by linarith⟩
  obtain ⟨s, c, hc⟩ := approx_char ⟨fun x => f x - (ε : ℂ), by fun_prop⟩
    (fun g x => by simp [hc]) he
  let F := ∑ X ∈ s, c X • X.char
  have co : Continuous F := by
    unfold F
    change Continuous (fun x => (∑ X ∈ s, c X • X.char) x)
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact continuous_finsetSum _ fun X _ => (continuous_const (y := c X)).smul X.urep.continuous_char
  have bounds (x) : |(f x-ε) - (F x).re| < ε := by
    simpa [F, Finset.sum_apply] using (Complex.abs_re_le_norm _).trans_lt (hc x)
  refine ⟨F, co, Submodule.sum_mem _ (fun X _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, X.urep.char_rep⟩)), fun x => le_trans ?_ (hle x), hε.trans_le ?_⟩
  · linarith [(abs_lt.mp (bounds x)).1]
  · have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi' : Integrable F μ := co.integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa [integral_sub hi (integrable_const _)] using
      integral_mono (hi.sub (integrable_const (2*ε))) hi'.re
        (fun x => show f x - 2*ε ≤ (F x).re by linarith [(abs_lt.mp (bounds x)).2])

open Window

variable {ι : Type} (S : Size ι) (s : Set ι) (k : ι → K)

def Moments : Prop :=
  ∀ F : K → ℂ, Continuous F → F ∈ Submodule.span ℂ (Set.range FRep.char) →
    Sharp S s (fun i => (F (k i)).re) (∫ x, (F x).re ∂μ)

variable {S s k}

omit [TopologicalSpace.MetrizableSpace K] in
lemma Moments.one (h : Moments S s k) : Sharp S s (fun _ => (1 : ℝ)) 1 := by
  simpa using h (fun _ => 1) continuous_const (Submodule.subset_span ⟨_, FRep.char_one⟩)

lemma Moments.center (h : Moments S s k) {l : Filter Window} (hl : Broad l) (m : Kind)
    {P : K → ℝ} (ht : Test P) (hp : ∀ g x, P (g*x*g⁻¹) = P x) :
    Tendsto (test S s m (P ∘ k)) l (𝓝 (∫ x, P x ∂μ)) := by
  have lo {P} (ht : Test P) (hp : ∀ g x, P (g*x*g⁻¹) = P x)
      (b : ℝ) (hb : b < ∫ x, P x ∂μ) :
      ∀ᶠ w in l, b < test S s m (P ∘ k) w := by
    obtain ⟨F, hF, hF', hle, hb⟩ := ht.pw hp hb
    obtain ⟨M, hM⟩ := (isCompact_range (Complex.continuous_re.comp hF).norm).bddAbove
    have t := (h F hF hF').test_all h.one (fun i => hM ⟨_, rfl⟩) hl m
    filter_upwards [t.eventually_const_lt hb] with w hw
    exact hw.trans_le (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle _)
      (rate_pos ..).le)
  refine tendsto_order.mpr ⟨lo ht hp, fun b hb => ?_⟩
  filter_upwards [lo ht.neg (by simp [hp]) (-b) (by simpa [integral_neg] using hb)] with w hw
  simpa [test] using hw

section
open scoped BigOperators
variable {A : Type} [Group A] [Fintype A] (q : K →* A) (r : A → K)

def sym (P : K → ℝ) (x : K) := 𝔼 a, P (r a * x * (r a)⁻¹)

lemma Test.sym {P : K → ℝ} (ht : Test P) :
    Test (sym r P) ∧ (∫ x, sym r P x ∂μ) = ∫ x, P x ∂μ := by
  have h (g) : MeasurePreserving (fun x => g*x*g⁻¹) μ μ :=
    (measurePreserving_mul_right μ g⁻¹).comp (measurePreserving_mul_left μ g)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨M, hM⟩ := ht.bounded
    refine ⟨M, fun x => (Finset.abs_expect_le ..).trans
      ((Finset.expect_le_expect fun _ _ => hM _).trans ?_)⟩
    simp
  · have h₁ : ∀ᵐ x ∂μ, ∀ a, ContinuousAt P (r a * x * (r a)⁻¹) :=
      ae_all_iff.mpr fun a => (h (r a)).quasiMeasurePreserving.ae ht.ae
    filter_upwards [h₁] with x hx
    unfold Blocks.sym
    simp only [Finset.expect_eq_sum_div_card]
    have hc (a) : ContinuousAt (fun x => P (r a*x*(r a)⁻¹)) x :=
      (hx a).comp (f := fun x => r a*x*(r a)⁻¹) (by fun_prop)
    fun_prop
  · have hi := ht.minorant.1
    simp only [Blocks.sym, Finset.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum]
    swap
    · exact fun a _ => (h (r a)).integrable_comp_of_integrable hi
    have e (g : K) : (∫ x, P (g*x*g⁻¹) ∂μ) = ∫ x, P x ∂μ :=
      (integral_mul_left_eq_self (fun x => P (x*g⁻¹)) g).trans
        (integral_mul_right_eq_self P _)
    simp_rw [e]
    rw [← Finset.expect_eq_sum_div_card]
    simp

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace.MetrizableSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma sym_center (hr : ∀ a, q (r a) = a)
    {P : K → ℝ} (hp : ∀ g, q g = 1 → ∀ x, P (g*x*g⁻¹) = P x) (g x : K) :
    sym r P (g*x*g⁻¹) = sym r P x := by
  unfold sym Finset.expect
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (q g)) _ _ fun a => ?_
  change _ = P (r (a*q g)*x*(r (a*q g))⁻¹)
  rw [← hp (r a * g * (r (a*q g))⁻¹) (by simp [hr]) (r (a*q g)*x*_)]
  group

end
