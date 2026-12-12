module

public import OAI.Yamabe.TorusCap.Chambers.LabelFacts
public import OAI.Yamabe.Monopole.TorusCentralizers

/-!
# Labels as roots in the effective gauge group

Our labels for multiplicity p yield p-th roots of the central sign
in the effective group (`root_labels₂`, `root_labelsNew`).

At the new slope they give a transversal to conjugacy. Indeed, working
upstairs in SU(2)³ × Circle we have unique dominant angles; the covering
ambiguity is removed by choosing small angles in the last two components.
See `labelsNew_complete` and `labelsNew_unique`.

At p = 2 no auxiliary label duplicates the active conjugacy class.
Test via the square upstairs, which is independent of lift: the active
label lifts to a square root of a specific central element, but no auxiliary
label does. See `inactive₂_not_conj`.
-/

namespace OAI

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

noncomputable section

namespace LabelRepresentatives

/-! ## Central extensions with kernel of exponent two -/

section
variable {G H : Type*} [Group G] [Group H]

structure CentralTwoTorsionExtension (q : G →* H) : Prop where
  surjective : Function.Surjective q
  central {k : G} : q k = 1 → ∀ x, Commute k x
  sq {k : G} : q k = 1 → k ^ 2 = 1

variable {q : G →* H} {x y : G}

theorem CentralTwoTorsionExtension.sq_eq (hq : CentralTwoTorsionExtension q) (h : q x = q y) :
    x ^ 2 = y ^ 2 := by
  have hk : q (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  calc
    _ = (x * y⁻¹ * y) ^ 2 := by rw [inv_mul_cancel_right]
    _ = y ^ 2 := by rw [(hq.central hk y).mul_pow, hq.sq hk, one_mul]

theorem CentralTwoTorsionExtension.lift_conj (hq : CentralTwoTorsionExtension q)
    (h : IsConj (q x) (q y)) :
    ∃ x', IsConj x x' ∧ q x' = q y := by
  obtain ⟨b, hb⟩ := isConj_iff.mp h
  obtain ⟨a, rfl⟩ := hq.surjective b
  exact ⟨_, isConj_iff.mpr ⟨a, rfl⟩, by rw [map_mul, map_mul, map_inv, hb]⟩

theorem central_eq (hz : ∀ a, Commute x a) (h : IsConj x y) : y = x := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp h
  rw [← (hz a).eq, mul_inv_cancel_right]

theorem central_power {z : G} {n : ℕ} (hz : ∀ a, Commute z a) (h : IsConj x y)
    (hx : x ^ n = z) : y ^ n = z :=
  central_eq hz (hx ▸ h.pow n)

end

/-! ## Selected lift of the sign -/

open Real (fourierChar)

theorem exp_half : fourierChar (1 / 2) = -1 := by
  apply Circle.ext
  rw [Real.fourierChar_apply, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  simp

theorem exp_neg_iff (x : ℝ) :
    fourierChar x = -1 ↔ ∃ n : ℤ, x = n + (1 / 2 : ℝ) := by
  rw [← exp_half, turns_exp_eq_iff]
  exact exists_congr fun _ => sub_eq_iff_eq_add

def sign : DiagonalTorus := ![-1, -1, -1, 1]

theorem sign_simple (i : Fin 3) : sign i.castSucc = -1 := by fin_cases i <;> rfl

theorem diag_power_iff (t : TorusAngles) (n : ℕ) :
    t.diag ^ n = sign ↔
      (∀ i : Fin 3, ∃ k : ℤ, n * t i.castSucc = k + (1 / 2 : ℝ)) ∧
      (∃ k : ℤ, n * t 3 = k) := by
  rw [← TorusAngles.diag_nsmul, funext_iff]
  simp only [TorusAngles.diag_apply, nsmul_eq_mul]
  constructor
  · intro h
    exact ⟨fun i => (exp_neg_iff _).mp ((h _).trans (sign_simple i)), turns_exp_eq_one.mp (h 3)⟩
  · rintro ⟨hs, hl⟩ i
    exact Fin.lastCases (turns_exp_eq_one.mpr hl)
      (fun j => ((exp_neg_iff _).mpr (hs j)).trans (sign_simple j).symm) i

variable {t : TorusAngles}

theorem diag_active₂ : active₂.diag ^ 2 = sign := by
  rw [diag_power_iff]
  refine ⟨fun i => ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rw [active₂_simple]
    norm_num
  · rw [show active₂ 3 = 0 from rfl]
    norm_num

theorem quarter {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 2))
    (h : ∃ k : ℤ, 2 * x = k + (1 / 2 : ℝ)) : x = 1 / 4 := by
  obtain ⟨k, hk⟩ := h
  have hl : (-1 : ℝ) < k := by linarith only [hx.1, hk]
  have hu : (k : ℝ) < 1 := by linarith only [hx.2, hk]
  norm_cast at hl hu
  have : k = 0 := by omega
  rw [this, Int.cast_zero] at hk
  linarith only [hk]

theorem diag_inactive₂ (ht : t ∈ inactive₂) : t.diag ^ 2 ≠ sign := by
  intro h
  rw [diag_power_iff] at h
  push_cast at h
  obtain ⟨i, hi⟩ := ht.2.1
  exact hi (quarter (ht.1.1.1 i) (h.1 i))

/-! ## The projection -/

theorem centralTwoTorsionExtension_proj : CentralTwoTorsionExtension GaugeGroup.proj0 := by
  have c1 (x) : Commute GaugeGroup.k1 x := GaugeGroup.sign_k1.commute x
  have c2 (x) : Commute GaugeGroup.k2 x := GaugeGroup.sign_k2.commute x
  have s1 : GaugeGroup.k1 ^ 2 = 1 := by rw [pow_two, GaugeGroup.sign_k1.sq]
  have s2 : GaugeGroup.k2 ^ 2 = 1 := by rw [pow_two, GaugeGroup.sign_k2.sq]
  refine ⟨GaugeGroup.proj0_surjective, ?_, ?_⟩
  · intro k hk x
    rcases (GaugeGroup.proj0_eq_one _).mp hk with rfl | rfl | rfl | rfl
    · exact Commute.one_left _
    · exact c1 x
    · exact c2 x
    · exact (c1 x).mul_left (c2 x)
  · intro k hk
    rcases (GaugeGroup.proj0_eq_one _).mp hk with rfl | rfl | rfl | rfl
    · exact one_pow _
    · exact s1
    · exact s2
    · rw [(c1 _).mul_pow, s1, s2, one_mul]

theorem lift_sign : DiagonalTorus.lift sign = GaugeGroup.zLift := by
  apply CoveringGaugeGroup.ext
  · intro i
    rw [DiagonalTorus.pr_lift, sign_simple, Sp1.diag_neg, map_one]
    rfl
  · rfl

theorem central_sign (x) : Commute (DiagonalTorus.lift sign) x := by
  rw [lift_sign]
  exact GaugeGroup.sign_zLift.commute x

theorem gauge_sign : DiagonalTorus.gauge sign = GaugeGroup.z := by
  rw [DiagonalTorus.gauge_apply, lift_sign, GaugeGroup.proj0_zLift]

theorem lift_pow_eq (t : TorusAngles) (n : ℕ) :
    DiagonalTorus.lift t.diag ^ n = DiagonalTorus.lift sign ↔ t.diag ^ n = sign := by
  rw [← map_pow, DiagonalTorus.lift_injective.eq_iff]

theorem isConj_proj {g h : CoveringGaugeGroup} (hc : IsConj g h) : IsConj (GaugeGroup.proj0 g)
    (GaugeGroup.proj0 h) := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp hc
  exact isConj_iff.mpr ⟨GaugeGroup.proj0 a, by rw [map_mul, map_mul, map_inv]⟩

theorem char_power (w : Weight) (t : TorusAngles) (p : ℕ) :
    w.char (t.diag ^ p) = -1 ↔ ∃ n : ℤ, p * w.eval t = n + (1 / 2 : ℝ) := by
  rw [← TorusAngles.diag_nsmul, Weight.char_diag, map_nsmul, nsmul_eq_mul, exp_neg_iff]

theorem char_sign (w : Weight) : w.char sign = -1 := by
  rw [← diag_active₂, char_power]
  push_cast
  exact labels₂_half_eval active₂_mem w

theorem root_iff (t : TorusAngles) (p : ℕ) :
    DiagonalTorus.gauge t.diag ^ p = GaugeGroup.z ↔
      ∀ w : Weight, ∃ n : ℤ, p * w.eval t = n + (1 / 2 : ℝ) := by
  rw [← map_pow, ← gauge_sign, ← div_eq_one, ← map_div, DiagonalTorus.gauge_eq_one_iff_char]
  exact forall_congr' fun w => by rw [map_div, char_sign, div_eq_one, char_power]

/-! ## Canonical angle choices

In components C,D, measure the real parts. They are unchanged by conjugacy,
and can be toggled by ineffective signs `k1` (both) and `k2` (C).
-/

open CoveringGaugeGroup (pr last)
open scoped Quaternion
open Real

def reC (x : CoveringGaugeGroup) : ℝ := (pr 2 x : ℍ).re
def reD (x : CoveringGaugeGroup) : ℝ := (last x : ℂ).re

theorem re_conj {x y : CoveringGaugeGroup} (h : IsConj x y) :
    reC x = reC y ∧ reD x = reD y := by
  obtain ⟨h₁, h₂⟩ := CoveringGaugeGroup.isConj_iff_pr.mp h
  exact ⟨(Sp1.isConj_iff_re ..).mp (h₁ 2), by unfold reD; rw [h₂]⟩

theorem reC_diag (t : TorusAngles) : reC (DiagonalTorus.lift t.diag) = cos (2 * π * t 2) := by
  exact Sp1.diag_cos _

theorem reD_diag (t : TorusAngles) : reD (DiagonalTorus.lift t.diag) = cos (2 * π * t 3) := by
  rw [reD, DiagonalTorus.last_lift, TorusAngles.diag_apply, fourierChar_apply, Complex.exp_ofReal_mul_I_re]

theorem flipD (x : CoveringGaugeGroup) : reD (GaugeGroup.k1 * x) = -reD x := by
  rw [reD, map_mul, show last GaugeGroup.k1 = -1 from rfl, neg_mul, one_mul]
  simp [reD]

theorem flipC (x : CoveringGaugeGroup) : reC (GaugeGroup.k2 * x) = -reC x := by
  rw [reC, map_mul, show pr 2 GaugeGroup.k2 = -1 from rfl, neg_mul, one_mul]
  simp [reC]

theorem keepD (x : CoveringGaugeGroup) : reD (GaugeGroup.k2 * x) = reD x := by
  rw [reD, map_mul, show last GaugeGroup.k2 = 1 from rfl, one_mul]
  rfl

theorem exists_nonneg (g : GaugeGroup) :
    ∃ x, GaugeGroup.proj0 x = g ∧ 0 ≤ reC x ∧ 0 ≤ reD x := by
  obtain ⟨x, hx, hd⟩ : ∃ x, GaugeGroup.proj0 x = g ∧ 0 ≤ reD x := by
    obtain ⟨x, rfl⟩ := GaugeGroup.proj0_surjective g
    rcases le_total 0 (reD x) with h | h
    · exact ⟨x, rfl, h⟩
    · exact ⟨GaugeGroup.k1 * x, by simp, by rwa [flipD, neg_nonneg]⟩
  rcases le_total 0 (reC x) with h | h
  · exact ⟨x, hx, h, hd⟩
  · exact ⟨GaugeGroup.k2 * x, by simp [hx], by rwa [flipC, neg_nonneg], by rwa [keepD]⟩

theorem unique_pos {x y : CoveringGaugeGroup} (hx : 0 < reC x ∧ 0 < reD x)
    (hy : 0 < reC y ∧ 0 < reD y)
    (he : GaugeGroup.proj0 x = GaugeGroup.proj0 y) : x = y := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, GaugeGroup.proj0 k = 1 ∧ x = k * y :=
    ⟨x * y⁻¹, by rw [map_mul, map_inv, he, mul_inv_cancel], (inv_mul_cancel_right ..).symm⟩
  rcases (GaugeGroup.proj0_eq_one _).mp hk with rfl | rfl | rfl | rfl
  · exact one_mul _
  · rw [flipD, neg_pos] at hx
    exact (lt_asymm hx.2 hy.2).elim
  · rw [flipC, neg_pos] at hx
    exact (lt_asymm hx.1 hy.1).elim
  · rw [mul_assoc, flipD, keepD, neg_pos] at hx
    exact (lt_asymm hx.2 hy.2).elim

theorem small_of_cos {r : ℝ} (hr : |r| ≤ 1 / 2) (h : 0 ≤ cos (2 * π * r)) :
    |r| ≤ 1 / 4 := by
  rw [← cos_abs, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at h
  by_contra! hq
  exact h.not_gt (cos_neg_of_pi_div_two_lt_of_lt
    (by nlinarith only [hq, pi_pos]) (by nlinarith only [hr, pi_pos]))

theorem cos_pos_small {r : ℝ} (hr : |r| < 1 / 4) : 0 < cos (2 * π * r) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hr
  exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

theorem pos_labels {k : ℕ} (ht : t ∈ labelsNew k) :
    0 < reC (DiagonalTorus.lift t.diag) ∧ 0 < reD (DiagonalTorus.lift t.diag) := by
  obtain ⟨hc, hd⟩ := strict_labelsNew ht
  rw [reC_diag, reD_diag]
  have h : 0 ≤ t 2 := (ht.1.1.1 2).1
  exact ⟨cos_pos_small (by rwa [abs_of_nonneg h]), cos_pos_small hd⟩

theorem last_small (ht : t ∈ smallBox) : t 3 ∈ Set.Ioc (-1 / 2) (1 / 2) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht.2.2
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

theorem exists_small (g : GaugeGroup) : ∃ t ∈ smallBox, IsConj g (DiagonalTorus.gauge t.diag) := by
  obtain ⟨x, rfl, hc, hd⟩ := exists_nonneg g
  obtain ⟨t, ht, hl, h⟩ := TorusAngles.exists_dominant x
  rw [(re_conj h).1, reC_diag] at hc
  rw [(re_conj h).2, reD_diag] at hd
  have hc' : t 2 ∈ Set.Icc 0 (1 / 2) := ht 2
  have hac : |t 2| ≤ 1 / 2 := by rw [abs_of_nonneg hc'.1]; exact hc'.2
  have had : |t 3| ≤ 1 / 2 := abs_le.mpr ⟨by simpa [neg_div] using hl.1.le, hl.2⟩
  exact ⟨t, smallBox_iff.mpr ⟨ht 0, ht 1,
    ⟨hc'.1, (le_abs_self _).trans (small_of_cos hac hc)⟩, small_of_cos had hd⟩, isConj_proj h⟩

end LabelRepresentatives

/-! ## Label roots -/

open LabelRepresentatives
variable {t u : TorusAngles}

public theorem root_labels₂ (ht : t ∈ labels₂) : DiagonalTorus.gauge t.diag ^ 2 = GaugeGroup.z := by
  rw [root_iff]
  push_cast
  exact labels₂_half_eval ht

public theorem inactive₂_not_conj (ht : t ∈ inactive₂) :
    ¬ IsConj (DiagonalTorus.gauge t.diag) (DiagonalTorus.gauge active₂.diag) := by
  intro hc
  obtain ⟨x, hxc, hxe⟩ := centralTwoTorsionExtension_proj.lift_conj
    (x := DiagonalTorus.lift active₂.diag) (y := DiagonalTorus.lift t.diag) hc.symm
  apply diag_inactive₂ ht
  rw [← lift_pow_eq, ← centralTwoTorsionExtension_proj.sq_eq hxe]
  exact central_power central_sign hxc ((lift_pow_eq ..).mpr diag_active₂)

public theorem root_labelsNew {k : ℕ} (ht : t ∈ labelsNew k) :
    DiagonalTorus.gauge t.diag ^ (Slope.new k).multiplicity = GaugeGroup.z :=
  (root_iff ..).mpr ht.2

public theorem labelsNew_complete (k : ℕ) (x : GaugeGroup)
    (hx : x ^ (Slope.new k).multiplicity = GaugeGroup.z) :
    ∃ t ∈ labelsNew k, IsConj x (DiagonalTorus.gauge t.diag) := by
  obtain ⟨t, ht, hc⟩ := exists_small x
  exact ⟨t, ⟨ht, (root_iff ..).mp
    (central_power (fun g => GaugeGroup.sign_z.commute g) hc hx)⟩, hc⟩

public theorem labelsNew_unique {k : ℕ} (ht : t ∈ labelsNew k) (hu : u ∈ labelsNew k)
    (hc : IsConj (DiagonalTorus.gauge t.diag) (DiagonalTorus.gauge u.diag)) : t = u := by
  obtain ⟨x, hxc, hxe⟩ := centralTwoTorsionExtension_proj.lift_conj
    (x := DiagonalTorus.lift t.diag) (y := DiagonalTorus.lift u.diag) hc
  have hp := pos_labels ht
  rw [(re_conj hxc).1, (re_conj hxc).2] at hp
  rw [unique_pos hp (pos_labels hu) hxe] at hxc
  exact TorusAngles.Dominant.unique ht.1.1.1 hu.1.1.1 hxc (last_small ht.1) (last_small hu.1)

end
end Yamabe.TorusCap.Chambers

end OAI
