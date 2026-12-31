module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Act
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Weather
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.NegligibleParameters

import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Octave

/-!
# Limits at octave centers

After dividing by the diverging octave, the mantle's excess and cost bounds vanish.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

variable {I : Type} {U : UFrame I}

private lemma vanish {f : I → ℝ} (h : Infinitesimal (U.cls f)) :
    Tendsto f U.f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have a := infinitesimal_iff.mp h n
  have b : ∀ᶠ i in U.f, (n : ℝ) * |f i| < 1 := by
    ultra [a] with i h
    exact h
  filter_upwards [b] with i hi
  rw [Real.dist_eq,sub_zero]
  exact lt_of_mul_lt_mul_left (hi.trans ((div_lt_iff₀ hε).mp hn)) (Nat.cast_nonneg n)

namespace Frame

lemma Center.negligible_inv {s : Frame U} {j} (hc : s.Center j) :
    Negligible s.M (U.cls fun i => (octave (j i))⁻¹) := by
  apply (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.dneg s).mono
  apply leO_of_le
  · ultra with i
    exact inv_nonneg.mpr (octave_pos _).le
  · unfold Frame.d
    unfold Frame.Center at hc
    ultra [hc] with i h
    rw [Scale.d, neg_div, Real.exp_neg]
    apply inv_anti₀ (Real.exp_pos _)
    refine le_trans ?_ (octave_mono ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans h.1))
    apply (Real.le_log_iff_exp_le (octave_pos _)).mp
    rw [octave, Real.log_pow, Scale.M, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (100 : ℝ)⁻¹ ≤ 1/2).trans half_log_two)
      (Nat.cast_nonneg _)

variable {s : Frame U} {j : I → ℕ}

theorem Center.width_gt (hc : s.Center j) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ i in U.f, 1 < octave (j i) * w := by
  have h := vanish hc.negligible_inv.infinitesimal
  filter_upwards [h.eventually (gt_mem_nhds hw)] with i hi
  apply (div_lt_iff₀' (octave_pos (j i))).mp
  rw [one_div]
  exact hi

lemma Center.mean_error (hc : s.Center j) {r} (hr : Moderate s.M (U.cls r)) :
    Tendsto (fun i => (octave (j i))⁻¹ * (2 * r i * r i)) U.f (𝓝 0) :=
  vanish (hc.negligible_inv.mul_moderate (((_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 2).mul hr).mul hr)).infinitesimal

lemma Center.cost_error (hc : s.Center j) {r} (hr : Moderate s.M (U.cls r)) (w : ℝ) :
    Tendsto (fun i => (octave (j i))⁻¹ * (2 * r i * r i) + (2 * r i * (s i).d) * w) U.f (𝓝 0) := by
  have h : Tendsto (fun i => 2 * r i * (s i).d) U.f (𝓝 0) :=
    vanish ((((_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 2).mul hr).mul_negligible (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.dneg s)).infinitesimal)
  simpa using (hc.mean_error hr).add (h.mul_const w)

end Frame

namespace Scale.Admissible

open ArithmeticIntersections

variable {K : Sky} {s : Scale} {L : Shape K}

theorem other_bound (h : s.Admissible L) : L.otherMass ≤ 1 := by
  obtain ⟨e,_,_,_,b,k,_,_,f,_⟩ := h
  rw [Shape.otherMass,e]
  calc
    _ ≤ (b.profile (G := K.G)).mass :=
      integral_mono L.thick.integrable b.profile.integrable fun z =>
        (f z).elim (fun a => a.trans_le (b.profile.nonneg z)) Eq.le
    _ = b.mass := b.mass_profile
    _ ≤ 1 := by
      rw [Box.mass,k.age,one_mul]
      exact b.band.short.trans (by norm_num [bandwidth])

lemma cost_bound (h : s.Admissible L) (hs : s.Large)
    {q w r : ℝ} (hq : 0 < q) (hw : 0 < w) (hr : 0 < r) :
    q⁻¹ * (2 * r * (r * L.mass + q * w * L.mass)) ≤
    q⁻¹ * (2 * r * r) + (2 * r * s.d) * w := by
  have a : L.mass ≤ s.d :=
    h.2.2.2.1.trans (pow_le_of_le_one s.d_pos.le hs.d_le (by decide))
  calc
    _ ≤ q⁻¹ * (2 * r * (r * 1 + q * w * s.d)) := by gcongr; exact a.trans hs.d_le
    _ = _ := by field_simp

end Scale.Admissible

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
