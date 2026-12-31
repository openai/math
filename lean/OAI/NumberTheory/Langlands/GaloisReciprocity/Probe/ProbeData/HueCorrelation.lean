module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Hue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Signal
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.SignalBasic
import OAI.MeasureTheory.Langlands.SubgroupIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# The signed column signal has autocorrelation H
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open MeasureTheory.Langlands

open LinearAlgebra.Langlands.MatrixTape _root_.MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
    (d : ProbeData ι S) (m : Modulation S)

private def blend (g : S) (b : d.I ⊕ d.J → ℂ) (a : S) :=
  (m.b a : ℂ) * m.b (g * a) * d.collision a (g * a) b

private lemma blend_eq (g b a) :
    d.blend m g b a =
      ∑ i, ∑ j, conj (d.joint m i j a) * d.joint m i j (g * a) *
        (b (.inl i) * conj (b (.inr j))) := by
  rw [blend, collision, map_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [joint, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

variable {d m}

private lemma Basic.continuous_product (hd : d.Basic) (hm : m.Basic) (g : S) (x : ℂ) (i j) :
    Continuous (fun a => conj (d.joint m i j a) * d.joint m i j (g * a) * x) :=

  let h := (hd.lc_joint hm i j).continuous
  ((Complex.continuous_conj.comp h).mul (h.comp (continuous_const.mul continuous_id))).mul
    continuous_const

private lemma Basic.continuous_blend (hd : d.Basic) (hm : m.Basic) (g b) :
    Continuous (d.blend m g b) := by
  rw [show d.blend m g b = _ from funext (blend_eq d m g b)]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hd.continuous_product hm g _ i j

private lemma Basic.int_blend (hd : d.Basic) (hm : m.Basic) (g b) :
    (∫ a, d.blend m g b a ∂haarProb S) =
      ∑ i, ∑ j, d.r m i j g * (b (.inl i) * conj (b (.inr j))) := by
  have hint i j := (hd.continuous_product hm g (b (.inl i) * conj (b (.inr j))) i j)
    |>.integrable_of_hasCompactSupport (μ := haarProb S) (HasCompactSupport.of_compactSpace _)
  simp_rw [blend_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp only [integral_mul_const, r]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- From the on-mask overlaps to the compact-group correlation formula. -/
theorem Basic.overlap_H (hd : d.Basic) (hm : m.Basic) (P : d.I ⊕ d.J → Param (galMask K S))
    (F : K → E) (off : ∀ x ∉ galMask K S, F x = 0)
    (ip : ∀ a k : galMask K S,
      ⟪F (a : K)⁻¹, F ((k * a : galMask K S) : K)⁻¹⟫ =
        m.b (galMask.gal K S a) * m.b (galMask.gal K S (k * a)) *
        (d.collision (galMask.gal K S a) (galMask.gal K S (k * a))
          (fun i => d.block P i k)).re)
    (k : K) :
    (∫ x, ⟪F x, F (x * k⁻¹)⟫ ∂haarProb K) = d.H P m k := by
  rw [← integral_inv_eq_self]
  simp_rw [← mul_inv_rev]
  rw [integral_haarProb_openSubgroup (galMask K S)]
  swap
  · intro x hx
    rw [off x⁻¹ (mt inv_mem_iff.mp hx), inner_zero_left]
  by_cases hk : k ∈ galMask K S
  · lift k to galMask K S using hk
    rw [galMask.index, H_coe, HMask]
    congr 1
    let φ := galMask.gal K S
    let b := fun i => d.block P i k
    have hc := hd.continuous_blend hm (φ k) b
    rw [← hd.int_blend hm (φ k) b, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← (haarProb_preserving φ (galMask.gal_surjective K S)).map_eq,
      integral_map]
    rotate_left
    · exact φ.continuous.aemeasurable
    · exact (Complex.continuous_re.comp hc).aestronglyMeasurable
    congr 1
    funext a
    refine (ip a k).trans ?_
    rw [map_mul, blend, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.re_ofReal_mul]
  · have h (a : galMask K S) : F (k * a)⁻¹ = 0 :=
      off _ (fun hm => hk ((mul_mem_cancel_right a.property).mp (inv_mem_iff.mp hm)))
    simp only [inner_zero_right, integral_zero, zero_div, h, H_notMem d P m hk]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
