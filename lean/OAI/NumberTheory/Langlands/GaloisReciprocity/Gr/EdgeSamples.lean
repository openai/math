module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Many
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fee and histogram edge sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped ENNReal
open Filter MeasureTheory
open scoped Topology

theorem mean_difference {L N : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L] [CompleteLattice N] [Ranked N] [CutOK N]
    {F : Score L} {G : Score N} (hf : F.L1) (hg : G.L1)
    {a b : ℝ} (he : a * rk (⊤ : L) = rk (⊤ : N) * b) :
    let f := fun t => a * rk (F.ge t) - rk (G.ge t) * b
    Integrable f ∧ ∫ t, f t = a * F.mean - b * G.mean := by
  obtain ⟨ihf, eqf⟩ := Score.mean_by_layer hf
  obtain ⟨ihg, eqg⟩ := Score.mean_by_layer hg
  dsimp only
  have eq : ∀ t, a * rk (F.ge t) - rk (G.ge t) * b =
      a * (rk (F.ge t) - if t ≤ 0 then rk (⊤ : L) else 0) -
      b * (rk (G.ge t) - if t ≤ 0 then rk (⊤ : N) else 0) := by
    intro t
    split
    · rw [mul_sub, he]
      ring
    · ring
  simp_rw [eq, eqf, eqg]
  refine ⟨(ihf.const_mul _).sub (ihg.const_mul _), ?_⟩
  rw [integral_sub (ihf.const_mul _) (ihg.const_mul _), integral_const_mul, integral_const_mul]

variable {I : Type} {U : UFrame I}

theorem many_real (p : I → ℝ → ℝ)
    (hn : ∀ᶠ i in U.f, ∀ t, 0 ≤ p i t) (hm : ∀ᶠ i in U.f, Integrable (p i))
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∫ t, p i t ≤ ε) :
    ∀ᶠ b in Bins.many U, Tendsto (fun i => ∑ j, p i ((b i).edge j)) U.f (𝓝 0) := by
  have h : Tendsto (fun i => ∫ t, p i t) U.f (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ he => hn.mono fun i hi => he.trans_le (integral_nonneg hi),
      fun _ he => (hp _ (half_pos he)).mono fun i hi => hi.trans_lt (half_lt_self he)⟩
  have l : Tendsto (fun i => ∫⁻ t, ENNReal.ofReal (p i t)) U.f (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.tendsto_ofReal h).congr' ?_
    filter_upwards [hn, hm] with i hi hm using ofReal_integral_eq_lintegral_ofReal hm (.of_forall hi)
  have ht := Bins.tendsto_sum_edge _
    (hm.mono fun i hi => hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal) l
  filter_upwards [Bins.many_tendsto ht] with b hb
  rw [← ENNReal.toReal_zero]
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb).congr' ?_
  filter_upwards [hn] with i hi
  dsimp
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hi _), ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun _ _ => hi _

theorem many_ereal (p : I → ℝ → EReal)
    (hn : ∀ᶠ i in U.f, ∀ t, 0 ≤ p i t) (hm : ∀ᶠ i in U.f, Measurable (p i))
    (hp : Tendsto (fun i => ∫⁻ t, (p i t).toENNReal) U.f (𝓝 0)) :
    ∀ᶠ b in Bins.many U, Tendsto (fun i => ∑ j, p i ((b i).edge j)) U.f (𝓝 0) := by
  have ht := Bins.tendsto_sum_edge _ (hm.mono fun _ h => h.ereal_toENNReal.aemeasurable) hp
  filter_upwards [Bins.many_tendsto ht] with b hb
  rw [← EReal.coe_ennreal_zero]
  refine ((continuous_coe_ennreal_ereal.tendsto _).comp hb).congr' ?_
  filter_upwards [hn] with i hi
  let f : ℝ≥0∞ →+ EReal := ⟨⟨(↑), EReal.coe_ennreal_zero⟩, EReal.coe_ennreal_add⟩
  change f (∑ _, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => EReal.coe_toENNReal (hi _)

theorem many_fits {L : I → Type} [∀ i, CompleteLattice (L i)]
    {Y : ∀ i, Score (L i)} (hy : ∀ᶠ i in U.f, (Y i).Bounded) :
    ∀ᶠ b in Bins.many U, ∀ᶠ i in U.f, (b i).Fits (Y i) := by
  apply Bins.many_eventually (P := fun j => j.2.Fits (Y j.1))
  exact Bins.eventually_random_of_forall (.of_forall fun _ => hy.mono fun i hi =>
    let ⟨r,_,hr⟩ := hi.exists_inRange
    ⟨r,fun _ _ h => h.fits hr⟩)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
