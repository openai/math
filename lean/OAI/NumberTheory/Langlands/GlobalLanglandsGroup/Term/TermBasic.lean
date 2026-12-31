module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.Terms
public import OAI.MeasureTheory.Langlands.PeriodicIntegration
import OAI.NumberTheory.Langlands.RealizationBasic
import OAI.NumberTheory.Langlands.AdelicHeight

/-!
# Bounded distributions

Translate and average a Sobolev-bounded distribution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

def Bounded (π : HilbRep G) (d : ℕ) (L : π.ASmooth →ₗ[ℂ] ℂ) : Prop :=
  ∃ C, 0 < C ∧ π.IsSobolev d C L

lemma Invariant.bounded (h : Invariant π s L) : ∃ d, Bounded π d L := h.bound

variable {d : ℕ}

lemma Bounded.continuous (h : Bounded π d L) (v : π.ASmooth) :
    Continuous (fun g => L (π.aρ g v)) := by
  obtain ⟨_, -, hL⟩ := h
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  have hc := (HilbRep.continuous_on_level (ℓ := L) (fun _ => hL.continuous) hm).comp
    ((continuous_const (y := (⟨v, hv⟩ : π.aLevel m))).prodMk continuous_id)
  exact hc

lemma Invariant.continuous (h : Invariant π s L) (v : π.ASmooth) :
    Continuous (fun g => L (π.aρ g v)) :=
  let ⟨_, hb⟩ := h.bounded
  hb.continuous v

lemma Bounded.zero : Bounded π d 0 := by
  refine ⟨1, one_pos, fun m _ v _ => ?_⟩
  rw [LinearMap.zero_apply, norm_zero]
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

lemma Bounded.add {L' : π.ASmooth →ₗ[ℂ] ℂ}
    (h : Bounded π d L) (h' : Bounded π d L') :
    Bounded π d (L + L') := by
  obtain ⟨C, hC, e⟩ := h
  obtain ⟨C', hC', e'⟩ := h'
  refine ⟨C + C', by positivity, fun m hm v hv => ?_⟩
  rw [LinearMap.add_apply, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (e m hm v hv) (e' m hm v hv))

lemma Bounded.smul (h : Bounded π d L) (c : ℂ) : Bounded π d (c • L) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact Bounded.zero
  obtain ⟨C, hC, e⟩ := h
  refine ⟨‖c‖ * C, by positivity, fun m hm v hv => ?_⟩
  rw [LinearMap.smul_apply, norm_smul, mul_assoc _ C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (e m hm v hv) (norm_nonneg _)

variable [NeZero n] [HaveAutoGrowth]

lemma Bounded.growth (h : Bounded π d L) (hu : π.Unitary) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ g (m : ℕ), 0 < m → ∀ v ∈ π.aLevel m,
      ‖L (π.aρ g v)‖ ≤ C * height g ^ D * m ^ d * π.aSemi d v := by
  obtain ⟨C, hC, e⟩ := h
  obtain ⟨D, B, hB, hg⟩ := HaveAutoGrowth.translate_bound n F d
  exact ⟨D, C * B, mul_pos hC hB, hg hu hC.le e⟩

lemma Bounded.translate (h : Bounded π d L) (hu : π.Unitary) (g : G) :
    Bounded π d (L.comp (π.aρ g).toLinearMap) := by
  obtain ⟨D, C, hC, e⟩ := h.growth hu
  exact ⟨_, mul_pos hC (pow_pos (height_pos g) D), e g⟩

lemma Bounded.average (h : Bounded π d L) (hu : π.Unitary)
    {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} {μ : Measure H} (hμ : IsPeriod Γ μ)
    {c : H → ℂ} {f : H → G} (hc : Continuous c) (hf : Continuous f)
    (hp : ∀ v, LeftPeriodic Γ (fun x => c x * L (π.aρ (f x) v))) :
    ∃ L', Bounded π d L' ∧ ∀ v, L' v = ∫ x, c x * L (π.aρ (f x) v) ∂μ := by
  have hi v := hμ.integrable (hc.mul ((h.continuous v).comp hf)) (hp v)
  let T : π.ASmooth →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ x, c x * L (π.aρ (f x) v) ∂μ
      map_add' := fun u v => by
        simp only [map_add, mul_add]
        exact integral_add (hi u) (hi v)
      map_smul' := fun a v => by
        simp only [map_smul, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _) }
  obtain ⟨D, C, hC, e⟩ := h.growth hu
  obtain ⟨K, hK, hr⟩ := hμ.reps
  have hcost : Continuous fun x => ‖c x‖ * (C * height (f x) ^ D) :=
    hc.norm.mul (continuous_const.mul ((continuous_height.comp hf).pow D))
  obtain ⟨B, hB⟩ := hK.bddAbove_image hcost.continuousOn
  refine ⟨T, ⟨max 1 B, by positivity, fun m hm v hv => hμ.bounded_integral ?_⟩, fun _ => rfl⟩
  intro x
  obtain ⟨γ, hγ, hx⟩ := hr x
  have hp' := hp v γ hγ x
  beta_reduce at hp'
  rw [← hp', norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (e _ m hm v hv) (norm_nonneg _)) ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((hB ⟨_, hx, rfl⟩).trans (le_max_right _ _)) (by positivity)) (apply_nonneg _ _)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
