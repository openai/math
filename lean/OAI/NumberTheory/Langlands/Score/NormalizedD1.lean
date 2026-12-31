module

public import OAI.NumberTheory.Langlands.Score.NormalizedBounds
public import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Normalized L¹ and two-score laws
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Score

open _root_.MeasureTheory Filter

variable {L : Type*} [CompleteLattice L] [Ranked L] (F G : Score L)

variable [CutOK L]

theorem nd1_nonneg : 0 ≤ F.nd1 G :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (rk_nonneg _)

theorem nd1_comm : F.nd1 G = G.nd1 F := by
  unfold nd1
  rw [d1_eq_integral, d1_eq_integral]
  simp only [rdist_comm (F.ge _)]

@[simp] theorem nd1_self : F.nd1 F = 0 := by simp [nd1, d1_eq_integral]

variable {F G} {H : Score L}

theorem nd1_triangle (hf : F.L1) (hg : G.L1) (hh : H.L1) :
    F.nd1 H ≤ F.nd1 G + G.nd1 H := by
  rw [nd1, nd1, nd1, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (rk_nonneg _)
  have i := integrable_rdist_ge hf hg
  have j := integrable_rdist_ge hg hh
  rw [d1_eq_integral, d1_eq_integral, d1_eq_integral, ← integral_add i j]
  exact integral_mono (integrable_rdist_ge hf hh) (i.add j) (fun _ => rdist_triangle ..)

theorem nd1_le_nd2 (hf : F.L2) (hg : G.L2) : F.nd1 G ≤ F.nd2 G := by
  rw [nd1, nd2]
  rcases (rk_nonneg (⊤ : L)).eq_or_lt with h|h
  · rw [← h]; simp
  conv_lhs => rw [← Real.mul_self_sqrt h.le, ← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀' (Real.sqrt_pos.2 h)).mpr (d1_le_sqrt_mul_d2 hf hg))
    (Real.sqrt_nonneg _)

theorem nlaw_of_pair {φ : ℝ × ℝ → ℝ} (h : (F.pairGrid G).Realizes H φ) :
    MeasurePreserving φ (F.npairLaw G) H.nlaw := by
  refine ⟨h.meas, ?_⟩
  rw [npairLaw, nlaw, h.law, law_pairGrid, Measure.map_smul _ h.meas.aemeasurable]

theorem npairLaw_of_pair {K : Score L} {φ ψ : ℝ × ℝ → ℝ}
    (h : (F.pairGrid G).Realizes H φ) (i : (F.pairGrid G).Realizes K ψ) :
    MeasurePreserving (fun x => (φ x, ψ x)) (F.npairLaw G) (H.npairLaw K) := by
  refine ⟨h.meas.prodMk i.meas, ?_⟩
  rw [npairLaw, npairLaw, h.pairLaw i, law_pairGrid,
    Measure.map_smul _ (h.meas.prodMk i.meas).aemeasurable]

theorem fst_nlaw (F G : Score L) :
    MeasurePreserving Prod.fst (F.npairLaw G) F.nlaw :=
  nlaw_of_pair (F.realizes_fst G)

theorem snd_nlaw (F G : Score L) :
    MeasurePreserving Prod.snd (F.npairLaw G) G.nlaw :=
  nlaw_of_pair (F.realizes_snd G)

theorem npairLaw_swap (F G : Score L) :
    MeasurePreserving Prod.swap (F.npairLaw G) (G.npairLaw F) :=
  npairLaw_of_pair (F.realizes_snd G) (F.realizes_fst G)

omit [CutOK L] in
theorem L1.nlaw (h : F.L1) : Integrable (fun x => x) F.nlaw :=
  Integrable.smul_measure h ENNReal.ofReal_ne_top

omit [CutOK L] in
theorem L2.nlaw (h : F.L2) : Integrable (fun x => x^2) F.nlaw :=
  Integrable.smul_measure h ENNReal.ofReal_ne_top

theorem integrable_nd1 (hf : F.L1) (hg : G.L1) :
    Integrable (fun p => |p.1 - p.2|) (F.npairLaw G) :=
  (((F.fst_nlaw G).integrable_comp_of_integrable hf.nlaw).sub
    ((F.snd_nlaw G).integrable_comp_of_integrable hg.nlaw)).abs

theorem InRange.ae_nlaw {a b : ℝ} (h : F.InRange a b) :
    ∀ᵐ x ∂F.nlaw, x ∈ Set.Icc a b :=
  Measure.ae_smul_measure (F.ae_mem_iff.mpr h) _

theorem InRange.nd2_sq_le {a b : ℝ} (hf : F.InRange a b) (hg : G.InRange a b) :
    F.nd2 G ^ 2 ≤ (b-a) * F.nd1 G := by
  rw [nd2_sq_eq_integral, nd1_eq_integral, ← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_nd1 hf.l2.l1 hg.l2.l1).const_mul _)
  filter_upwards [(F.fst_nlaw G).quasiMeasurePreserving.ae hf.ae_nlaw,
    (F.snd_nlaw G).quasiMeasurePreserving.ae hg.ae_nlaw]
  rintro p ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_nonneg _)

end OAI.NumberTheory.Langlands.Score
