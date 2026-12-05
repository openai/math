module

public import OAI.Yamabe.TorusCap.Chambers.LabelFacts
public import OAI.Yamabe.Monopole.TorusCentralizers

namespace OAI

/-!
# Labels as roots in the effective gauge group

The labels for each cap meridian have p-th power the central sign.
At p=3 our labels give a transversal to conjugacy: indeed each root
lifts uniquely upon fixing its cube, and upstairs we have the
ordinary dominant-angles description.
At p=2 we also check that no auxiliary label used by the transport
argument duplicates the active conjugacy class.
-/

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

noncomputable section

namespace RootComputation

/-! ## Central extensions with kernel of exponent two -/

section
variable {G H : Type*} [Group G] [Group H]

structure CentralTwoTorsionExtension (q : G →* H) : Prop where
  surjective : Function.Surjective q
  central {k : G} : q k = 1 → ∀ x, Commute k x
  sq {k : G} : q k = 1 → k ^ 2 = 1

variable {q : G →* H} {x y : G}

theorem CentralTwoTorsionExtension.sq_eq (hq : CentralTwoTorsionExtension q) (h : q x = q y) : x ^ 2 = y ^ 2 := by
  have hk : q (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  calc
    _ = (x * y⁻¹ * y) ^ 2 := by rw [inv_mul_cancel_right]
    _ = y ^ 2 := by rw [(hq.central hk y).mul_pow, hq.sq hk, one_mul]

theorem CentralTwoTorsionExtension.cube_lift (hq : CentralTwoTorsionExtension q) (b : H) (z : G) (h : b ^ 3 = q z) :
    ∃ a : G, q a = b ∧ a ^ 3 = z := by
  obtain ⟨a, rfl⟩ := hq.surjective b
  let k := z * (a ^ 3)⁻¹
  have hk : q k = 1 := by
    unfold k
    rw [map_mul, map_inv, map_pow, h, mul_inv_cancel]
  refine ⟨k * a, by rw [map_mul, hk, one_mul], ?_⟩
  rw [(hq.central hk a).mul_pow, show k ^ 3 = k ^ 2 * k from pow_succ k 2, hq.sq hk, one_mul]
  exact inv_mul_cancel_right _ _

theorem CentralTwoTorsionExtension.lift_conj (hq : CentralTwoTorsionExtension q) (h : IsConj (q x) (q y)) :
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

theorem CentralTwoTorsionExtension.lift_cube_conj (hq : CentralTwoTorsionExtension q) {z : G} (hz : ∀ a, Commute z a)
    (hx : x ^ 3 = z) (hy : y ^ 3 = z) (h : IsConj (q x) (q y)) : IsConj x y := by
  obtain ⟨x', hc, he⟩ := hq.lift_conj h
  have hc3 : x' ^ 3 = z := central_power hz hc hx
  have : x' = y := by
    apply mul_left_cancel (a := x' ^ 2)
    calc
      x' ^ 2 * x' = z := (pow_succ x' 2).symm.trans hc3
      _ = y ^ 2 * y := hy.symm.trans (pow_succ y 2)
      _ = x' ^ 2 * y := by rw [hq.sq_eq he]
  exact this ▸ hc

end

/-! ## Selected lift of the sign -/

open Real (fourierChar)

theorem exp_half : fourierChar (1/2) = -1 := by
  apply Circle.ext
  rw [Real.fourierChar_apply, show 2 * Real.pi * (1/2) = Real.pi by ring]
  simp

theorem exp_neg_iff (x : ℝ) :
    fourierChar x = -1 ↔ ∃ n : ℤ, x = n + (1/2 : ℝ) := by
  rw [← exp_half, turns_exp_eq_iff]
  exact exists_congr fun _ => sub_eq_iff_eq_add

def sign : DiagonalTorus := ![-1, -1, -1, 1]

theorem sign_simple (i : Fin 3) : sign i.castSucc = -1 := by fin_cases i <;> rfl

theorem diag_power_iff (t : TorusAngles) (n : ℕ) :
    t.diag ^ n = sign ↔
      (∀ i : Fin 3, ∃ k : ℤ, n * t i.castSucc = k + (1/2 : ℝ)) ∧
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

theorem quarter {x : ℝ} (hx : x ∈ Set.Icc 0 (1/2))
    (h : ∃ k : ℤ, 2*x = k + (1/2 : ℝ)) : x = 1/4 := by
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

theorem char_labels₂ (ht : t ∈ labels₂) (w : Weight) :
    w.char (t.diag ^ 2) = -1 := by
  rw [map_pow, Weight.char_diag, pow_two, ← AddChar.map_add_eq_mul, ← two_mul, exp_neg_iff]
  exact labels₂_half_eval ht w

theorem diag_labels₃ (ht : t ∈ labels₃) : t.diag ^ 3 = sign := by
  rw [diag_power_iff]
  push_cast
  exact ⟨labels₃_half_simple ht, labels₃_integral_last ht⟩

theorem normalize_labels₃ (ht : t.Dominant) (hd : t 3 ∈ Set.Ioc (-1/2) (1/2))
    (h : t.diag ^ 3 = sign) : t ∈ labels₃ := by
  rw [diag_power_iff] at h
  push_cast at h
  constructor
  · intro i
    obtain ⟨k, hk⟩ := h.1 i
    have hl : (-1 : ℝ) < k := by linarith only [(ht i).1, hk]
    have hu : (k : ℝ) ≤ 1 := by linarith only [(ht i).2, hk]
    norm_cast at hl hu
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · left; push_cast at hk; linarith only [hk]
    · right; push_cast at hk; linarith only [hk]
  · obtain ⟨k, hk⟩ := h.2
    have hl : (-2 : ℝ) < k := by linarith only [hd.1, hk]
    have hu : (k : ℝ) < 2 := by linarith only [hd.2, hk]
    norm_cast at hl hu
    rcases show k = -1 ∨ k = 0 ∨ k = 1 by omega with rfl|rfl|rfl
    · left; push_cast at hk; linarith only [hk]
    · right; left; push_cast at hk; linarith only [hk]
    · right; right; push_cast at hk; linarith only [hk]

theorem labels₃_last (ht : t ∈ labels₃) : t 3 ∈ Set.Ioc (-1/2) (1/2) := by
  rcases ht.2 with h|h|h <;> rw [h] <;> norm_num

/-! ## The projection -/

theorem centralTwoTorsionExtension_proj : CentralTwoTorsionExtension GaugeGroup.proj0 := by
  have c1 (x) : Commute GaugeGroup.k1 x := GaugeGroup.sign_k1.commute x
  have c2 (x) : Commute GaugeGroup.k2 x := GaugeGroup.sign_k2.commute x
  have s1 : GaugeGroup.k1 ^ 2 = 1 := by rw [pow_two, GaugeGroup.sign_k1.sq]
  have s2 : GaugeGroup.k2 ^ 2 = 1 := by rw [pow_two, GaugeGroup.sign_k2.sq]
  refine ⟨GaugeGroup.proj0_surjective, ?_, ?_⟩
  · intro k hk x
    rcases (GaugeGroup.proj0_eq_one _).mp hk with rfl|rfl|rfl|rfl
    · exact Commute.one_left _
    · exact c1 x
    · exact c2 x
    · exact (c1 x).mul_left (c2 x)
  · intro k hk
    rcases (GaugeGroup.proj0_eq_one _).mp hk with rfl|rfl|rfl|rfl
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

end RootComputation

/-! ## Label roots -/

open RootComputation
variable {t u : TorusAngles}

public theorem root_labels₂ (ht : t ∈ labels₂) : DiagonalTorus.gauge t.diag ^ 2 = GaugeGroup.z := by
  rw [← map_pow, ← gauge_sign, ← div_eq_one, ← map_div, DiagonalTorus.gauge_eq_one_iff_char]
  intro w
  rw [map_div, ← diag_active₂, char_labels₂ ht, char_labels₂ active₂_mem, div_self']

public theorem inactive₂_not_conj (ht : t ∈ inactive₂) :
    ¬ IsConj (DiagonalTorus.gauge t.diag) (DiagonalTorus.gauge active₂.diag) := by
  intro hc
  obtain ⟨x, hxc, hxe⟩ := centralTwoTorsionExtension_proj.lift_conj
    (x := DiagonalTorus.lift active₂.diag) (y := DiagonalTorus.lift t.diag) hc.symm
  apply diag_inactive₂ ht
  rw [← lift_pow_eq, ← centralTwoTorsionExtension_proj.sq_eq hxe]
  exact central_power central_sign hxc ((lift_pow_eq ..).mpr diag_active₂)

public theorem root_labels₃ (ht : t ∈ labels₃) : DiagonalTorus.gauge t.diag ^ 3 = GaugeGroup.z := by
  rw [← map_pow, diag_labels₃ ht, gauge_sign]

public theorem labels₃_complete (x : GaugeGroup) (hx : x ^ 3 = GaugeGroup.z) :
    ∃ t ∈ labels₃, IsConj x (DiagonalTorus.gauge t.diag) := by
  obtain ⟨a, ha, hc⟩ := centralTwoTorsionExtension_proj.cube_lift x (DiagonalTorus.lift sign) (hx.trans gauge_sign.symm)
  obtain ⟨t, ht, hd, hconj⟩ := TorusAngles.exists_dominant a
  have ht3 := central_power central_sign hconj hc
  refine ⟨t, normalize_labels₃ ht hd ((lift_pow_eq ..).mp ht3), ?_⟩
  rw [← ha]
  exact isConj_proj hconj

public theorem labels₃_unique (ht : t ∈ labels₃) (hu : u ∈ labels₃)
    (hc : IsConj (DiagonalTorus.gauge t.diag) (DiagonalTorus.gauge u.diag)) : t = u := by
  exact TorusAngles.Dominant.unique (labels₃_subset ht).1.1 (labels₃_subset hu).1.1
    (centralTwoTorsionExtension_proj.lift_cube_conj central_sign ((lift_pow_eq ..).mpr (diag_labels₃ ht))
      ((lift_pow_eq ..).mpr (diag_labels₃ hu)) hc)
    (labels₃_last ht) (labels₃_last hu)

end
end Yamabe.TorusCap.Chambers

end OAI
