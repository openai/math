module
public import OAI.Yamabe.Monopole.QuaternionAd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace OAI

/-!
Diagonal subgroup of Sp(1), normalizer and conjugacy.
-/
@[expose] public noncomputable section
namespace Yamabe.Monopole.Sp1

open Real
open scoped Quaternion ComplexConjugate

variable (g : Sp1) (z : Circle)

theorem mem_diag_iff : g ∈ diag.range ↔ g.b = 0 := by
  refine ⟨?_, fun hb => ?_⟩
  · rintro ⟨_, rfl⟩; apply b_diag
  · have hn : ‖g.a‖ ^ 2 = 1 := by
      simpa [hb, Complex.normSq_eq_norm_sq] using g.ab_normSq
    have ha : ‖g.a‖ = 1 := by nlinarith [norm_nonneg g.a]
    exact ⟨⟨g.a, mem_sphere_zero_iff_norm.mpr ha⟩, ext_ab rfl hb.symm⟩

theorem diag_neg : diag (-z) = -diag z := by apply ext_ab <;> simp

theorem j_mul_diag : j * diag z = diag z⁻¹ * j := by
  apply ext_ab <;> simp [a_mul, b_mul]

theorem j_sq : j ^ 2 = -1 := by apply ext_ab <;> simp [pow_two, a_mul, b_mul]

theorem commute_diag :
    Commute (diag z) g ↔ z ^ 2 = 1 ∨ g ∈ diag.range := by
  have h : z ^ 2 = 1 ↔ (z : ℂ) = conj (z : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inj, eq_inv_iff_mul_eq_one, pow_two]
  rw [h, mem_diag_iff]
  constructor
  · intro e
    have : ((z : ℂ) - conj (z : ℂ)) * g.b = 0 := by
      have := congrArg b e.eq
      rw [b_mul, b_mul, a_diag, b_diag] at this
      simp only [zero_mul, mul_zero, zero_add, add_zero] at this
      linear_combination this
    simpa only [mul_eq_zero, sub_eq_zero] using this
  · rintro (h|h)
    · apply ext_ab <;> simp [a_mul, b_mul, ← h, mul_comm]
    · apply ext_ab <;> simp [a_mul, b_mul, h, mul_comm]

open ImaginaryQuaternion

theorem ad_Z_eq_iff :
    ad g Z = Z ↔ g ∈ diag.range := by
  let z : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hd : i = diag z := ext_ab a_i b_i
  have hz : z^2 ≠ 1 := by
    intro e
    have := congrArg (fun z : Circle => (z : ℂ)) e
    rw [Circle.coe_pow] at this
    norm_num [z, Complex.I_sq] at this
  rw [ad_eq_iff, ← coe_i, ← coe_mul, ← coe_mul, coe_inj, hd, eq_comm]
  change Commute (diag z) g ↔ _; rw [commute_diag]
  simp only [hz, false_or]

theorem ad_diag_Z : ad (diag z) Z = Z := (ad_Z_eq_iff _).2 ⟨_, rfl⟩

theorem ad_Z_neg_iff :
    ad g Z = -Z ↔ ∃ z, g = diag z * j := by
  have e : ad j⁻¹ Z = -Z := by
    apply (ad j).injective
    rw [← ad_mul, mul_inv_cancel, map_one, map_neg, ad_j_Z, neg_neg]; rfl
  rw [show ad g Z = -Z ↔ ad (g*j⁻¹) Z = Z by rw [ad_mul, e, map_neg, neg_eq_iff_eq_neg],
    ad_Z_eq_iff]
  change (∃ z, diag z = g*j⁻¹) ↔ _
  apply exists_congr; intro z; rw [eq_mul_inv_iff_mul_eq, eq_comm]

/-- Subgroup preserving the Z-axis. -/
def Pin2 (g : Sp1) : Prop := ad g Z = Z ∨ ad g Z = -Z

theorem pin2_iff : g.Pin2 ↔ (∃ z, g = diag z) ∨ ∃ z, g = diag z * j := by
  rw [Pin2, ad_Z_neg_iff, ad_Z_eq_iff]
  change (∃ z, diag z = g) ∨ _ ↔ _
  simp only [eq_comm]

theorem Pin2.mul {g h : Sp1} (hg : g.Pin2) (hh : h.Pin2) : (g*h).Pin2 := by
  rw [Pin2, ad_mul]
  rcases hh with hh|hh
  · rw [hh]; exact hg
  · rw [hh, map_neg, neg_eq_iff_eq_neg, neg_inj, or_comm]; exact hg

theorem Pin2.inv {g : Sp1} (hg : g.Pin2) : g⁻¹.Pin2 := by
  unfold Pin2
  simp only [← (ad g).injective.eq_iff (a := ad g⁻¹ Z), ← ad_mul, mul_inv_cancel,
    map_one, map_neg]
  change Z = _ ∨ Z = _
  rcases hg with h|h <;> simp [h]

theorem exists_ad_scale_Z (v : ImaginaryQuaternion) : ∃ g, ad g (‖v‖ • Z) = v := by
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv]⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rcases exists_ad_Z (v := ‖v‖⁻¹ • v) (by simp [norm_smul, hv]) with ⟨g,h⟩
  exact ⟨g, by rw [map_smul, h, smul_inv_smul₀ hn]⟩

theorem exists_ad_iff (v w : ImaginaryQuaternion) : (∃ g, ad g v = w) ↔ ‖v‖ = ‖w‖ := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · intro h
    rcases exists_ad_scale_Z v with ⟨g,hg⟩
    rcases exists_ad_scale_Z w with ⟨p,hp⟩
    rw [h] at hg
    exact ⟨p*g⁻¹, by rw [← hg, ← ad_mul, inv_mul_cancel_right, hp]⟩

theorem norm_re_im :
    (g : ℍ).re ^ 2 + ‖ImaginaryQuaternion.im (g : ℍ)‖ ^ 2 = 1 := by
  refine Eq.trans ?_ g.normSq_coe
  rw [← norm_quat, quat_im, pow_two ‖_‖, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Quaternion.normSq_def']
  simp [add_assoc]

theorem isConj_iff_re (h : Sp1) : IsConj g h ↔ (g : ℍ).re = (h : ℍ).re := by
  rw [isConj_iff]
  constructor
  · rintro ⟨p,rfl⟩; rw [coe_mul, coe_mul, coe_inv, re_conjugate]
  · intro he
    have hi : ‖ImaginaryQuaternion.im (g : ℍ)‖ = ‖ImaginaryQuaternion.im (h : ℍ)‖ := by
      have hh := g.norm_re_im.trans h.norm_re_im.symm
      rw [he, add_right_inj] at hh
      simpa using congrArg Real.sqrt hh
    rcases (exists_ad_iff ..).mpr hi with ⟨p,hp⟩
    rw [ad_eq_iff, quat_im, quat_im] at hp
    refine ⟨p, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Sp1.ext
    rw [coe_mul, coe_mul, ← Quaternion.re_add_im (g : ℍ), he]
    rw [mul_add, hp, ← Quaternion.coe_commutes, ← add_mul, Quaternion.re_add_im]

theorem diag_cos (t : ℝ) :
    (diag (fourierChar t) : ℍ).re = cos (2 * π * t) := by
  rw [← a_re, a_diag, fourierChar_apply,
    Complex.exp_ofReal_mul_I_re]

theorem exists_dominant :
    ∃ t ∈ Set.Icc 0 (1/2), IsConj g (diag (fourierChar t)) := by
  have hp : 0 < 2 * π := by positivity
  refine ⟨arccos (g : ℍ).re / (2 * π), ⟨div_nonneg (arccos_nonneg _) hp.le, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hp]; linarith [arccos_le_pi (g : ℍ).re]
  · rw [isConj_iff_re, diag_cos, mul_div_cancel₀ _ hp.ne', cos_arccos]
    all_goals nlinarith [norm_re_im g]

theorem dominant_unique {s t : ℝ} (hs : s ∈ Set.Icc 0 (1/2)) (ht : t ∈ Set.Icc 0 (1/2))
    (h : IsConj (diag (fourierChar s)) (diag (fourierChar t))) : s = t := by
  rw [isConj_iff_re, diag_cos, diag_cos] at h
  have hp : 0 < 2 * π := by positivity
  have hmem {x} (hx : x ∈ Set.Icc 0 (1/2)) : 2 * π * x ∈ Set.Icc 0 π :=
    ⟨mul_nonneg hp.le hx.1, by nlinarith [hx.2]⟩
  exact mul_left_cancel₀ hp.ne' (strictAntiOn_cos.injOn (hmem hs) (hmem ht) h)

theorem isConj_diag (w : Circle) :
    IsConj (diag z) (diag w) ↔ z = w ∨ z⁻¹ = w := by
  constructor
  · rw [isConj_iff]
    rintro ⟨p,hp⟩
    rw [mul_inv_eq_iff_eq_mul] at hp
    by_cases ha : p.a = 0
    · have hb : p.b ≠ 0 := by
        intro hb; simpa [ha, hb] using p.ab_normSq
      right
      apply Circle.ext
      rw [Circle.coe_inv_eq_conj]
      apply mul_left_cancel₀ hb
      conv => rhs; rw [mul_comm]
      have := congrArg b hp
      simpa only [b_mul, a_diag, b_diag, mul_zero, zero_mul, zero_add, add_zero] using this
    · left
      apply Circle.ext
      apply mul_left_cancel₀ ha
      conv => rhs; rw [mul_comm]
      simpa [a_mul] using congrArg a hp
  · rintro (rfl|rfl)
    · exact IsConj.refl _
    · exact isConj_iff.mpr ⟨j, by rw [j_mul_diag, mul_inv_cancel_right]⟩

theorem isConj_diag_neg :
    IsConj (diag z) (-diag z) ↔ z ^ 2 = -1 := by
  have hn : z ≠ -z := by
    rw [Ne, ← Circle.coe_inj, Circle.coe_neg, eq_comm, neg_eq_self]
    simp
  rw [← diag_neg, isConj_diag, or_iff_right hn, ← neg_eq_iff_eq_neg, ← neg_one_mul,
    mul_inv_eq_iff_eq_mul, eq_comm, pow_two]

end Yamabe.Monopole.Sp1

end

end OAI
