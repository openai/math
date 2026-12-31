module

public import OAI.NumberTheory.Langlands.PairInd
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pairing by layers of cuts

Given flags F,G, the pairing equals the Lovász-type integral testing against
G's upper cuts, when F and the product in the pair law are integrable.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands.Score

section Kernel

private def kernel (x y t : ℝ) : ℝ :=
  (if t ≤ y then x else 0) - (if t ≤ 0 then x else 0)

private theorem kernel_aux (x y : ℝ) :
    Integrable (kernel x y) ∧
    (∫ t, kernel x y t) = x * y ∧
    (∫ t, ‖kernel x y t‖) = ‖x * y‖ := by
  have key (a b z : ℝ) (hab : a ≤ b) (h : (b - a) * z = x * y)
      (e : kernel x y = (Ioc a b).indicator (fun _ => z)) :
      Integrable (kernel x y) ∧ (∫ t, kernel x y t) = x*y ∧
        (∫ t, ‖kernel x y t‖) = ‖x*y‖ := by
    rw [e, ← h]
    refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _), ?_, ?_⟩
    · rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab)]
    · simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
        norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  rcases le_total 0 y with h|h
  · apply key 0 y x h (by ring)
    ext t
    rcases le_or_gt t 0 with ht|ht
    · simp [kernel, ht, ht.trans h, indicator, ht.not_gt]
    · simp [kernel, ht.not_ge, indicator, ht]
  · apply key y 0 (-x) h (by ring)
    ext t
    rcases le_or_gt t y with ht|ht
    · simp [kernel, ht, ht.trans h, indicator, ht.not_gt]
    · simp [kernel, ht.not_ge, indicator, ht]; split <;> simp

private theorem integrable_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (hm : Integrable (fun x => f x * g x) μ) :
    Integrable (Function.uncurry (fun ω t => kernel (f ω) (g ω) t)) (μ.prod volume) := by
  have hk : Measurable (Function.uncurry (fun ω t => kernel (f ω) (g ω) t)) :=
    let h := hf.comp (measurable_fst (β := ℝ))
    (h.ite (measurableSet_le measurable_snd (hg.comp measurable_fst)) measurable_const).sub
      (h.ite (measurableSet_le measurable_snd measurable_const) measurable_const)
  rw [integrable_prod_iff hk.aestronglyMeasurable]
  refine ⟨.of_forall fun ω => (kernel_aux (f ω) (g ω)).1, ?_⟩
  exact hm.norm.congr (.of_forall fun ω => (kernel_aux (f ω) (g ω)).2.2.symm)

end Kernel

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- The (signed) layer integrand computing F's pairing against G. -/
def pairLayer (F G : Score L) (t : ℝ) : ℝ :=
  F.pair (.ind (G.ge t)) - (if t ≤ 0 then F.mean else 0)

variable [CutOK L] {F G : Score L}

private theorem layer_aux {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {D : Grid Ω L} {f g : Ω → ℝ} (rf : D.Realizes F f) (rg : D.Realizes G g)
    (hf : F.L1) (hm : Integrable (fun ω => f ω * g ω) D.law) :
    Integrable (F.pairLayer G) ∧ F.pair G = ∫ t, F.pairLayer G t := by
  have hl : F.pairLayer G = fun t => ∫ ω, kernel (f ω) (g ω) t ∂D.law := by
    ext t
    have hs := rg.event_ge t
    rw [pairLayer, ← rg.cut_ge, rf.pair_ind hs, ← integral_indicator hs.meas]
    change _ = ∫ ω, {ω | t ≤ g ω}.indicator f ω - if t ≤ 0 then f ω else 0 ∂D.law
    split
    · rw [rf.mean, integral_sub ((rf.integrable hf).indicator hs.meas) (rf.integrable hf)]
    · simp only [sub_zero]
  have hk := integrable_kernel rf.meas rg.meas hm
  rw [hl, rf.pair rg, ← integral_integral_swap hk]
  exact ⟨hk.integral_prod_right, integral_congr_ae (.of_forall fun ω => (kernel_aux _ _).2.1.symm)⟩

/-- Layer integral formula; extends to any F in L¹ and G with finite absolute product. -/
theorem pair_by_layer (hf : F.L1) (hm : Integrable (fun p => p.1 * p.2) (F.pairLaw G)) :
    Integrable (F.pairLayer G) ∧ F.pair G = ∫ t, F.pairLayer G t :=
  layer_aux (F.realizes_fst G) (F.realizes_snd G) hf (by rwa [law_pairGrid])

theorem L2.pair_by_layer (hf : F.L2) (hg : G.L2) :
    Integrable (F.pairLayer G) ∧ F.pair G = ∫ t, F.pairLayer G t :=
  layer_aux (F.realizes_fst G) (F.realizes_snd G) hf.l1
    ((F.realizes_fst G).integrable_mul (F.realizes_snd G) hf hg)

theorem L1.pair_by_layer (hf : F.L1) (hg : G.Bounded) :
    Integrable (F.pairLayer G) ∧ F.pair G = ∫ t, F.pairLayer G t :=
  layer_aux (F.realizes_fst G) (F.realizes_snd G) hf
    ((F.realizes_fst G).integrable_mul_right (F.realizes_snd G) hf hg)

theorem Bounded.pair_by_layer (hf : F.Bounded) (hg : G.L1) :
    Integrable (F.pairLayer G) ∧ F.pair G = ∫ t, F.pairLayer G t :=
  layer_aux (F.realizes_fst G) (F.realizes_snd G) hf.l2.l1
    ((F.realizes_fst G).integrable_mul_left (F.realizes_snd G) hf hg)

/-- Pairing a flag with a cut, integrated over levels of the flag. -/
theorem pair_ind_by_layer (hf : F.L1) (x : L) :
    let f t := rk (x ⊓ F.ge t) - if t ≤ 0 then rk x else 0
    Integrable f ∧ F.pair (.ind x) = ∫ t, f t := by
  intro f
  have e : (ind x).pairLayer F = f := by ext t; simp [pairLayer, f]
  rw [← e, pair_comm]
  exact (bounded_ind x).pair_by_layer hf

theorem mean_by_layer (hf : F.L1) :
    let f t := rk (F.ge t) - if t ≤ 0 then rk (⊤ : L) else 0
    Integrable f ∧ F.mean = ∫ t, f t := by
  simpa only [top_inf_eq, pair_ind_top] using pair_ind_by_layer hf ⊤

end OAI.NumberTheory.Langlands.Score
