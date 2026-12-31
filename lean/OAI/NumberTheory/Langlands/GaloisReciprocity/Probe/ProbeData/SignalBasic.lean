module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Signal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.WavePair
import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.IsLocallyConstant.LCTranslate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open MeasureTheory.Langlands Langlands

open scoped ComplexConjugate
open _root_.MeasureTheory

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}

section

variable {d : ProbeData ι S} {m : Modulation S}

lemma Basic.lc_joint (hd : d.Basic) (hm : m.Basic) (i j) :
    IsLocallyConstant (d.joint m i j) :=
  ((hm.lc.prodMk hd.lc_x).prodMk hd.lc_y).comp
    (fun a => (a.1.1 : ℂ) * a.1.2 i * conj (a.2 j))

lemma Basic.lc_r (hd : d.Basic) (hm : m.Basic) (i j) :
    IsLocallyConstant (d.r m i j) :=
  (hd.lc_joint hm i j).mul_left.comp
    (fun z => ∫ a, conj (d.joint m i j a) * z a ∂haarProb S)

variable (d m)

lemma r_inv (i j) (g : S) :
    d.r m i j g⁻¹ = conj (d.r m i j g) := by
  unfold r
  rw [← integral_conj, ← integral_mul_left_eq_self _ g]
  simp only [inv_mul_cancel_left, map_mul, starRingEnd_self_apply, mul_comm]

/-- Weight on a tensor pair. -/
def pairMass (i : d.I) (j : d.J) : ℝ :=
  ∫ a, ‖d.joint m i j a‖ ^ 2 ∂haarProb S

lemma pairMass_nonneg (i j) : 0 ≤ d.pairMass m i j :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma r_one (i j) : d.r m i j 1 = d.pairMass m i j := by
  unfold r pairMass
  rw [← integral_complex_ofReal]
  simp only [one_mul, Complex.conj_mul', Complex.ofReal_pow]

lemma norm_joint_sq (i j a) :
    ‖d.joint m i j a‖ ^ 2 = m.b a ^ 2 * ‖d.x a i‖ ^ 2 * ‖d.y a j‖ ^ 2 := by
  simp [joint, mul_pow]

variable {d m}

lemma Basic.sum_pairMass (hd : d.Basic) (hm : m.Basic) :
    ∑ i, ∑ j, d.pairMass m i j = ∫ a, m.b a ^ 2 ∂haarProb S := by
  have hi i j : Integrable (fun a => ‖d.joint m i j a‖ ^ 2) (haarProb S) :=
    ((hd.lc_joint hm i j).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold pairMass
  simp_rw [← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum]
  · simp only [norm_joint_sq, ← Finset.mul_sum, hd.unit_y, hd.unit_x, mul_one]
  · exact fun i _ => integrable_finsetSum _ (fun j _ => hi i j)

lemma r_of_invar {g} (hd : d.Invar g) (hm : m.Invar g) (i j) :
    d.r m i j g = d.pairMass m i j := by
  rw [← r_one]
  unfold Modulation.Invar at hm
  simp only [r, joint, hm, hd.1, hd.2, one_mul]

lemma r_eq_zero (d : ProbeData ι S) {g}
    (h : ∀ a, m.b a ≠ 0 → m.b (g * a) = 0) (i j) :
    d.r m i j g = 0 := by
  unfold r
  rw [show (fun a => conj (d.joint m i j a) * d.joint m i j (g * a)) =
    fun _ => 0 from ?_, integral_zero]
  funext a
  by_cases ha : m.b a = 0
  · simp [joint, ha]
  · simp [joint, h a ha]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (d : ProbeData ι S) (P : d.I ⊕ d.J → Param (galMask K S)) (m : Modulation S)

lemma continuous_block (i) : Continuous (d.block P i) :=
  (P i).continuous_char.div_const _

lemma H_mem {k : K} (hk : k ∈ galMask K S) :
    d.H P m k = d.HMask P m ⟨k, hk⟩ := dite_eq_left hk

lemma H_coe (k : galMask K S) : d.H P m k = d.HMask P m k :=
  d.H_mem P m k.property

lemma H_notMem {k : K} (hk : k ∉ galMask K S) : d.H P m k = 0 := dite_eq_right hk

variable {d P m}

lemma Basic.continuous_HMask (hd : d.Basic) (hm : m.Basic)
    (P : d.I ⊕ d.J → Param (galMask K S)) :
    Continuous (d.HMask P m) :=
  (Complex.continuous_re.comp
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hd.lc_r hm i j).continuous.comp (galMask.gal K S).continuous).mul
        ((d.continuous_block P _).mul
          (Complex.continuous_conj.comp (d.continuous_block P _))))).div_const _

lemma Basic.continuous_H (hd : d.Basic) (hm : m.Basic)
    (P : d.I ⊕ d.J → Param (galMask K S)) :
    Continuous (d.H P m) := by
  rw [continuous_iff_continuousAt]
  intro k
  by_cases hk : k ∈ galMask K S
  · apply ContinuousOn.continuousAt (s := galMask K S) _ ((galMask K S).isOpen.mem_nhds hk)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hd.continuous_HMask hm P).congr fun x => (d.H_coe P m x).symm
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [(galMask K S).isClosed.isOpen_compl.mem_nhds hk]
      with x hx using (d.H_notMem P m hx).symm

lemma Basic.block_one (hd : d.Basic) (hP : ∀ i, (P i).dim = d.size i) (i) :
    d.block P i 1 = 1 := by
  rw [block, Param.char_one_group, hP, div_self]
  exact Nat.cast_ne_zero.mpr (hd.size_pos i).ne'

lemma Basic.H_one (hd : d.Basic) (hm : m.Basic)
    (hP : ∀ i, (P i).dim = d.size i) :
    d.H P m 1 = (∫ a, m.b a ^ 2 ∂haarProb S) / S.toSubgroup.index := by
  rw [show d.H P m 1 = _ from d.H_coe P m 1, HMask]
  simp only [map_one, r_one, hd.block_one hP, mul_one, ← Complex.ofReal_sum,
    Complex.ofReal_re, hd.sum_pairMass hm]

lemma block_inv
    (hP : ∀ i k, (P i).char k⁻¹ = conj ((P i).char k)) (i k) :
    d.block P i k⁻¹ = conj (d.block P i k) := by
  rw [block, block, hP, map_div₀, map_natCast]

variable (m)

lemma HMask_inv
    (hP : ∀ i k, (P i).char k⁻¹ = conj ((P i).char k)) (k) :
    d.HMask P m k⁻¹ = d.HMask P m k := by
  unfold HMask
  conv_rhs => rw [← Complex.conj_re]
  simp only [map_inv, r_inv, block_inv hP, map_sum, map_mul]

lemma H_inv
    (hP : ∀ i k, (P i).char k⁻¹ = conj ((P i).char k)) (k) :
    d.H P m k⁻¹ = d.H P m k := by
  by_cases hk : k ∈ galMask K S
  · rw [d.H_mem P m hk, d.H_mem P m (inv_mem hk)]
    exact HMask_inv m hP ⟨k, hk⟩
  · rw [d.H_notMem P m hk, d.H_notMem P m (mt inv_mem_iff.mp hk)]

variable (d P)
variable [MeasurableSpace K] [BorelSpace K]

lemma theta_one : d.theta P m 1 = d.H P m 1 := by simp [theta]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
