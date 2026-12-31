module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Ember
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Smoke
import OAI.GroupTheory.Langlands.FourierTrig

/-!
# Fourier expansion for a wave
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open GroupTheory.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory
open scoped Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
variable {d : UDual G → ℝ}

private lemma mild_row (S : Smoke d) {f : G → ℝ} (c : Continuous f) :
    Mild d (fun X => ‖row X f‖) := by
  let F : C(G,ℝ) := ⟨f,c⟩
  refine ((Mild.const S.nonneg ‖F‖).mul S.dim).norm_mono (fun X => ?_)
  have k : Continuous (fun x => f x • X.ρ x) := c.smul X.urep.continuous_ρ
  refine ((Haar G).norm_cen_le k).trans ((Haar G).le k.norm (fun x => ?_))
  rw [norm_smul]
  exact mul_le_mul (F.norm_coe_le_norm x) (rep_bound ..) (norm_nonneg _) (norm_nonneg _)

private lemma expansion [MeasurableSpace G] [BorelSpace G] (f : C(G,ℂ))
    (s : Summable (fun X : UDual G => X.proj f)) (g : G) :
    HasSum (fun X : UDual G => (X.proj f g).re) (f g).re := by
  have e : (∑' X : UDual G, X.proj f) = f := by
    apply ext_of_fourier
    intro X
    rw [← X.fourierCLM_apply,X.fourierCLM.map_tsum s,tsum_eq_single X]
    · rw [X.fourierCLM_apply,X.fourier_proj]
    · intro Y n
      rw [X.fourierCLM_apply,X.fourier_proj_ne (Ne.symm n)]
  have k := s.hasSum
  rw [e] at k
  exact Complex.hasSum_re ((ContinuousMap.evalCLM ℂ g).hasSum k)

private lemma invert_spectrum (S : Smoke d) {f} (F : Spectrum d f) :
    Smolders d f where
  toSmoke := S
  row_mild ht := mild_row S (F.continuous ht)
  invert := by
    intro s t hs h g
    borelize G
    have c := F.continuous (hs.trans h)
    let W : C(G,ℂ) := ⟨fun x => (f t x⁻¹ : ℂ),
      Complex.continuous_ofReal.comp (c.comp continuous_inv)⟩
    let r X := Real.exp (-d X * (t-s))
    let T X := row X (f s)
    have e (X : UDual G) :
        X.fourier W = r X • T X := by
      refine Eq.trans ?_ (F.decay X hs h.le)
      have k : Continuous (fun x => f t x • X.ρ x) := c.smul X.urep.continuous_ρ
      calc
        _ = ∫ x, f t x⁻¹ • X.ρ x⁻¹ ∂haarProb G := by
          simp [UDual.fourier,URep.fourier,W]
        _ = _ := by
          rw [← haar_cen_integral (show Continuous (fun x => f t x⁻¹ • X.ρ x⁻¹) from
            k.comp continuous_inv)]
          exact haar_cen_inv k
    have a (X : UDual G) (x) :
        X.proj W x = (r X : ℂ) * (X.dim * (X.ρ x * T X).trace) := by
      rw [UDual.proj,e,X.poly_apply,smul_mul_assoc, Matrix.trace_smul,
        Matrix.trace_mul_comm,Complex.real_smul,mul_left_comm]
    have m := S.dim.mul (S.dim.mul (mild_row S (F.continuous hs)))
    have b := m.damp S.summable (sub_pos.mpr h)
    have q : Summable (fun X : UDual G => X.proj W) := by
      refine b.of_norm_bounded (fun X => ?_)
      rw [← neg_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun x => ?_)
      rw [a,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      rw [show row X (f s) = T X from rfl]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((trace_mul_bound ..).trans
          (mul_le_mul_of_nonneg_right (rep_bound ..) (norm_nonneg _)))
          (Nat.cast_nonneg _)) (Real.exp_pos _).le
    rw [show f t g = (W g⁻¹).re by simp [W]]
    refine (expansion W q g⁻¹).congr_fun (fun X => ?_)
    rw [a]
    simp [litTrace,r,T,-Complex.ofReal_exp]

public theorem smolder : Smolder :=
  fun P _ h => invert_spectrum (smoke P.nonneg P.scale) h.toSpectrum

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
