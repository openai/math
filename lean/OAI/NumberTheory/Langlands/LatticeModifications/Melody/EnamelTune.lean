module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.Interlude

/-!
# Reversed profile tunes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Melody

open CategoryTheory.Langlands


open scoped Ac
open Depths MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  {X : C}
  {β u : ℝ} (hp : 0 < β) (up : 0 < u)

def reverse (h : ℝ) (hp : 0 < β) (up : 0 < u) (X : C) : Melody where
  pitch t := if t ≤ 0 then 0 else (len C).profile X (β*(h-t))/u
  first ht := ite_eq_left ht
  mono := by
    intro a b hab
    dsimp
    split_ifs
    · rfl
    · exact div_nonneg ((len C).profile_nonneg ..) up.le
    · linarith
    · exact div_le_div_of_nonneg_right
        ((len C).profile_anti _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hab _) hp.le)) up.le

variable {x : Sb X} {h r a : ℝ}

lemma reverse_bound (hx : rate x ≤ r*u) :
    (reverse h hp up x.obj).pitch h ≤ r := by
  dsimp [reverse]
  split
  · exact (mul_nonneg_iff_of_pos_right up).mp ((rate_nonneg x).trans hx)
  · rw [sub_self, mul_zero]
    exact (div_le_iff₀ up).mpr hx

lemma reverse_tune (hh : 0 ≤ h) (hx : Killed (β*h) x.obj) (ha : 0 ≤ a) (he : a ≤ h) :
    (reverse h hp up x.obj).tune a =
      rk ((tau (β*(h-a)) _).push x) / (β*u) := by
  let p := (len C).profile x.obj
  trans ∫ t in (0:ℝ)..a, p (β*(h-t))/u
  · rw [tune, intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => ite_eq_right ht.1.not_ge)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun t => p (β*t)),
    intervalIntegral.integral_comp_mul_left p hp.ne',
    sub_zero, (len C).integral_profile _ (mul_nonneg hp.le (sub_nonneg.mpr he))
      (mul_nonneg hp.le hh), (len C).h_killed hx, ← (len C).sb_D,
    ← tau_range, ← (len C).sb_push_monic x.incl_monic, ← Mor.range_seq, tau_nat,
    Mor.range_seq, Sb.range_incl]
  change (β⁻¹ * _)/u = (len C).sb _ / _
  field_simp

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)]
  {A B D : FB C} {W v : ℝ}
  (e : IsoA (A ⊗ₒ B) D)
  {x : Sb (win W A)} {y : Sb (win W B)}

lemma reverse_duo (vp : 0 < v) (hh : 0 ≤ h) (hw : 0 ≤ W)
    (hx : Killed (β*h) x.obj) (hy : Killed (β*h) y.obj) :
    (reverse h hp up x.obj).duo (reverse h hp vp y.obj) h =
      rk (enamel e (β*h) x y)/(β*(u*v)) := by
  let p := (len C).profile x.obj
  let q := (len C).profile y.obj
  let r t := p (β*h-t) * q t
  trans ∫ t in (0:ℝ)..h, r (β*t)/(u*v)
  · rw [duo, intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp [reverse, r]
    rw [ite_eq_right ht.1.not_ge, ite_eq_right (sub_pos.mpr ht.2).not_ge,
      sub_sub_cancel, mul_sub, div_mul_div_comm]
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure (evalLaw C)
  have E := facet_length hw z (mul_nonneg hp.le hh) hx hy
  rw [evlen_eq_scalar] at E
  change _ = (len C).sb (((win W).iso e).hom.push _) / _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left r hp.ne',
    mul_zero, (len C).sb_push_monic ((win W).iso e).hom_monic, E]
  simp only [p, q, r, smul_eq_mul]
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Melody
