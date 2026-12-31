module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Coupon
public import OAI.NumberTheory.Langlands.BlochKato.Phi.Wheel
import OAI.MeasureTheory.Langlands.SubgroupIntegral
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Coupon rebate: the finite cast
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price BlochKato.Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

variable {K : GField} {D : Hub} {b : Glimmer D}

def label (K : GField) (σ : AbsGal ℚ) := (K.proj σ)⁻¹

lemma label_res (h : F ≤ K) (σ : AbsGal ℚ) :
    GField.res h (label K σ) = label F σ := by simp [label]

lemma label_eq {σ τ} : label K σ = label K τ ↔ K.proj σ = K.proj τ := inv_inj

lemma label_cont (K) : Continuous (label K) := K.continuous_proj.inv

lemma label_surj (K) : Function.Surjective (label K) :=
  inv_surjective.comp K.surjective_proj

structure Lineup (b : Glimmer D) (K : GField) where
  j : K.G → b.J
  u : K.G → ℝ
  lane : K.G → Profile K.G

abbrev density (b : Glimmer D) : ℝ := b.m.mass / b.J.toSubgroup.index

abbrev rate (b : Glimmer D) := Probe.rate b.k b.sharp

abbrev ratePlan (b : Glimmer D) := b.m.schedule b.ℓ b.k b.sharp

namespace Lineup

open scoped Classical

variable (L : Lineup b K)

structure Good : Prop where
  valid : b.m.Good b.ℓ
  name {g} : L.u g ≠ 0 → label K (L.j g) = g
  read (i : b.J) : L.u (label K i) = |b.m.b i|
  off {σ} : σ ∉ b.J → L.u (label K σ) = 0
  lane (g z) : L.lane g z = if z.2 = g then b.m.a z.1.toAdd * L.u g else 0

/-- Choosing the representatives to minimize total schedule, not needing
individual schedules to descend. -/
def Best (f : b.J → ℝ) : Prop :=
  ∀ i : b.J, f (L.j (label K i)) ≤ f i

theorem exists_lineup {M : GField} (inc : M ≤ F) (h : F ≤ K)
    {n} (desc : b.Descends M F n) (valid : b.m.Good b.ℓ)
    {a : b.J → Profile F.G} (pat : b.Pattern a)
    {f : b.J → ℝ} (hf : Continuous f) :
    ∃ L : Lineup b K, L.Good ∧ L.Best f := by
  let S (g : K.G) := {i : b.J | label K i = g}
  have first g : ∃ i : b.J, (S g).Nonempty →
      label K i = g ∧ ∀ k ∈ S g, f i ≤ f k := by
    by_cases h : (S g).Nonempty
    · obtain ⟨i, hi, hik⟩ := ((isClosed_eq ((label_cont K).comp continuous_subtype_val)
        continuous_const).isCompact.exists_isMinOn h hf.continuousOn)
      exact ⟨i, fun _ => ⟨hi, hik⟩⟩
    · exact ⟨1, (h · |>.elim)⟩
  choose j hj using first
  let u g := if (S g).Nonempty then |b.m.b (j g)| else 0
  let lane g := if (S g).Nonempty then
    (Mixed.refineSlot h (a (j g))).restrict
      (s := {z | z.2 = g}) (measurableSet_eq_fun measurable_snd measurable_const)
    else 0

  refine ⟨⟨j, u, lane⟩, ⟨valid, ?_, ?_, ?_, ?_⟩, fun i =>
    (hj _ ⟨i, rfl⟩).2 i rfl⟩
  · intro g hg
    exact (hj g (by_contra fun hn => hg (ite_eq_right hn))).1
  · intro i
    have hi : (S (label K i)).Nonempty := ⟨i, rfl⟩
    exact (ite_eq_left hi).trans (congrArg _ (desc.amp (label_eq.mp (by
      rw [← label_res h, (hj _ hi).1, label_res]))))
  · intro σ hσ
    refine ite_eq_right ?_
    rintro ⟨i, hi : label K i = _⟩
    refine hσ ((desc.mask σ).mp ?_)
    have : label M i = label M σ := by rw [← label_res (inc.trans h), hi, label_res]
    rw [← label_eq.mp this]
    exact (desc.mask i).mpr i.property
  · intro g z
    change lane g z = if _ then b.m.a _ * u g else 0
    by_cases hg : (S g).Nonempty
    · have e : (F.proj (j g))⁻¹ = GField.res h g := by
        change label F _ = _
        rw [← label_res h, (hj g hg).1]
      by_cases he : z.2 = g <;>
        simp [lane, hg, he, Mixed.refineSlot_apply, pat _, u, e, Glimmer.dose]
    · simp [lane, hg, u]

namespace Good

open MeasureTheory.Langlands

variable {L} (hL : L.Good)
include hL

lemma pulse : b.m.toPulse.Basic := hL.valid.basic.toBasic

lemma amp {g} (hg : L.u g ≠ 0) : |b.m.b (L.j g)| = L.u g := by
  rw [← hL.read, hL.name hg]

lemma nonneg (g) : 0 ≤ L.u g := by
  by_cases hg : L.u g = 0
  · exact hg.ge
  rw [← hL.amp hg]
  exact abs_nonneg _

lemma occupied {g z} (hz : L.lane g z ≠ 0) :
    z.2 = g ∧ b.m.a z.1.toAdd ≠ 0 ∧ L.u g ≠ 0 := by
  simpa [hL.lane] using hz

lemma step (g) : (L.lane g).Step := by
  unfold Profile.Step
  simp_rw [hL.lane]
  exact hL.pulse.step.map (fun t h => if h = g then t * L.u g else 0)

lemma read_over {M : GField} (inc : M ≤ F) {n} (desc : b.Descends M F n)
    {h : F ≤ K} {g} {i : b.J} (hi : GField.res h g = label F i) :
    L.u g = |b.m.b i| := by
  obtain ⟨σ, rfl⟩ := label_surj K g
  rw [label_res] at hi
  have hm : M.proj σ = M.proj i := label_eq.mp (by rw [← label_res inc, hi, label_res])
  rw [(desc.mask i).mpr i.property] at hm
  exact (hL.read ⟨σ, (desc.mask σ).mp hm⟩).trans (congrArg _ (desc.amp (label_eq.mp hi)))

omit hL in
lemma integral_label (f : K.G → ℝ) :
    (𝔼 g, f g) = ∫ σ, f (label K σ) ∂haarProb _ := by
  have hp : MeasurePreserving (label K) (haarProb _) (haarProb _) :=
    (Measure.measurePreserving_inv _).comp
      (haarProb_preserving ⟨K.proj, K.continuous_proj⟩ K.surjective_proj)
  rw [← integral_map hp.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    hp.map_eq, integral_fintype Integrable.of_finite]
  simp [haarProb_real_singleton, Nat.card_eq_fintype_card, smul_eq_mul,
    Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]

lemma integral_mask (f : K.G → ℝ) :
    (𝔼 g, L.u g ^ 2 * f g) =
      (∫ i, b.m.b i ^ 2 * f (label K i) ∂haarProb b.J) / b.J.toSubgroup.index := by
  rw [integral_label, integral_haarProb_openSubgroup b.J]
  · simp_rw [hL.read, sq_abs]
  · intro σ hσ
    rw [hL.off hσ]
    ring

lemma avg : (𝔼 g, L.u g ^ 2) = density b := by
  simpa only [mul_one] using! hL.integral_mask (fun _ => 1)

lemma economical {f} (hf : Continuous f) (hb : L.Best f) :
    (𝔼 g, L.u g ^ 2 * f (L.j g)) ≤
      (∫ i, b.m.b i ^ 2 * f i ∂haarProb b.J) / b.J.toSubgroup.index := by
  rw [hL.integral_mask]
  have hi {g : b.J → ℝ} (hg : Continuous g) :
      Integrable (fun i => b.m.b i ^ 2 * g i) (haarProb b.J) :=
    ((hL.valid.lc.continuous.pow _).mul hg).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact div_le_div_of_nonneg_right (integral_mono
    (hi ((show Continuous (f ∘ L.j) from continuous_of_discreteTopology).comp
      ((label_cont K).comp continuous_subtype_val)))
    (hi hf)
    (fun i => mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _))) (by positivity)

end Good
end Lineup

variable (b) (bad : Finset Nat.Primes) (δ : ℝ)

def tariff (i : b.J) : ℝ := ∑ p ∈ bad, ratePlan b δ p i

def ceiling : ℝ :=
  b.m.total / b.J.toSubgroup.index +
    density b * (rate b + b.m.slackCount * δ)

variable {b}

lemma cont_plan (hb : b.m.Good b.ℓ) (p) : Continuous (ratePlan b δ p) :=
  (hb.schedule_lc _ _ _ _).continuous

lemma cont_tariff (hb : b.m.Good b.ℓ) : Continuous (tariff b bad δ) :=
  continuous_finsetSum _ (fun p _ => cont_plan δ hb p)

lemma Lineup.Good.thrift {L : Lineup b K} (hL : L.Good)
    (hb : L.Best (tariff b bad δ)) (hs : ∀ p, p ∉ bad → b.m.toll p = .ordinary 0) :
    (𝔼 g, L.u g ^ 2 * tariff b bad δ (L.j g)) ≤ ceiling b δ := by
  refine (hL.economical (cont_tariff _ _ hL.valid) hb).trans_eq ?_
  unfold tariff ceiling ratePlan density
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum, hL.valid.sum_integral_schedule _ _ _ hs]
  · rw [add_div, mul_div_right_comm]
  · exact fun p _ => ((hL.valid.lc.continuous.pow _).mul
      (cont_plan δ hL.valid p)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma density_nonneg (b : Glimmer D) : 0 ≤ density b :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon
