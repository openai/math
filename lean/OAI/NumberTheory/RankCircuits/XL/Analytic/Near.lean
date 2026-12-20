module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Far
public import OAI.NumberTheory.Transcendence.Exponential.ME.Order

/-!
# Interior places

Evaluate the order of a light function at an upper half-plane point.
A horizontal place with residue field ℂ.
Also introduce the base parameter (j-a or inverse j) for indexing
horizontal places.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open scoped Manifold
open OAI.NumberTheory.Transcendence.Exponential.ME.Modular

lemma Works.holo {f} (h : Works f) : MDiff f := by
  obtain ⟨_, _, h⟩ := h.level
  exact h.holo

variable {x : X}

lemma Light.holo (h : Light x) : MDiff (face x) := h.works.holo

/-- A positive order unit (negative exponential of 1). -/
def tint : ℝ := (notch 1)⁻¹

lemma tint_pos : 0 < tint := inv_pos.mpr (one_pos.trans (notch_gt 1))
lemma tint_lt : tint < 1 := inv_lt_one_of_one_lt₀ (notch_gt 1)

def fade : ℕ∞ → ℝ := WithTop.recTopCoe 0 (fun n => tint ^ n)

lemma fade_top : fade ⊤ = 0 := rfl
lemma fade_coe (n : ℕ) : fade n = tint ^ n := rfl
lemma fade_zero : fade 0 = 1 := pow_zero tint

lemma fade_add (a b) : fade (a+b) = fade a * fade b := by
  cases a <;> cases b <;> simp [← ENat.natCast_add, -Nat.cast_add, fade_top, fade_coe, pow_add]

lemma fade_strictAnti : StrictAnti fade := by
  intro a b h
  cases a with
  | top => exact (not_top_lt h).elim
  | coe a =>
      cases b with
      | top => exact pow_pos tint_pos _
      | coe b => exact pow_lt_pow_right_of_lt_one₀ tint_pos tint_lt (WithTop.coe_lt_coe.mp h)

lemma exists_spot (τ : ℍ) :
    ∃ v : AbsoluteValue X ℝ, IsNonarchimedean v ∧
      ∀ x, Light x → v x = fade (ord τ (face x)) := by
  apply extend_abs
  · rw [face_zero, ord_zero, fade_top]
  · rw [face_one, (ord_eq_zero (f := 1) mdifferentiable_const).mpr one_ne_zero, fade_zero]
  · intro x hx hn
    rw [← fade_top]
    exact fade_strictAnti (lt_top_iff_ne_top.mpr (fun h =>
      hx.face_ne hn ((ord_eq_top hx.holo).mp h)))
  · intro x y hx hy
    rw [hx.face_mul hy, ord_mul hx.holo hy.holo, fade_add]
  · intro x y hx hy
    rw [hx.face_add hy, ← fade_strictAnti.antitone.map_min]
    exact fade_strictAnti.antitone le_ord_add

/-- Place defined by order at an interior point. -/
def spot (τ : ℍ) := (exists_spot τ).choose

lemma spot_nonarch (τ : ℍ) : IsNonarchimedean (spot τ) :=
  (exists_spot τ).choose_spec.1

lemma Light.spot_eq (hx : Light x) (τ : ℍ) :
    spot τ x = fade (ord τ (face x)) :=
  (exists_spot τ).choose_spec.2 x hx

lemma Light.spot_le (hx : Light x) (τ : ℍ) : spot τ x ≤ 1 := by
  rw [hx.spot_eq, ← fade_zero]
  exact fade_strictAnti.antitone bot_le

lemma Light.spot_one (hx : Light x) (τ : ℍ) :
    spot τ x = 1 ↔ face x τ ≠ 0 := by
  rw [hx.spot_eq, ← fade_zero, fade_strictAnti.injective.eq_iff, ord_eq_zero hx.holo]

lemma Light.spot_lt (hx : Light x) (τ : ℍ) :
    spot τ x < 1 ↔ face x τ = 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (hx.spot_le τ), Ne, hx.spot_one, not_not]

lemma Light.spot_pow (hx : Light x) (hn : x ≠ 0) (τ : ℍ) :
    ∃ n : ℕ, ord τ (face x) = n ∧ spot τ x = tint ^ n := by
  rw [hx.spot_eq]
  cases h : ord τ (face x) with
  | top => exact (hx.face_ne hn ((ord_eq_top hx.holo).mp h)).elim
  | coe n => exact ⟨n, rfl, rfl⟩

lemma spot_range (τ : ℍ) (hn : x ≠ 0) : ∃ i : ℤ, spot τ x = tint ^ i := by
  obtain ⟨a,b,ha,hb,bn,rfl⟩ := light_surj x
  obtain ⟨m,_,hm⟩ := ha.spot_pow (by rintro rfl; exact hn (zero_div _)) τ
  obtain ⟨n,_,hn'⟩ := hb.spot_pow bn τ
  exact ⟨m-n, by rw [map_div₀, hm, hn', zpow_sub₀ tint_pos.ne', zpow_natCast, zpow_natCast]⟩

open Filter Topology

lemma order_step {f g : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hc : analyticOrderAt f z = n) (hd : analyticOrderAt g z = n) :
    ∃ c, n < analyticOrderAt (fun y => f y - c * g y) z := by
  obtain ⟨a, ha, _, he⟩ := hf.analyticOrderAt_eq_natCast.mp hc
  obtain ⟨b, hb, hn, he'⟩ := hg.analyticOrderAt_eq_natCast.mp hd
  let c := a z / b z
  let r := fun y => a y / b y - c
  have ar : AnalyticAt ℂ r z := (ha.div hb hn).sub analyticAt_const
  have e : (fun y => f y - c * g y) =ᶠ[𝓝 z] g * r := by
    filter_upwards [he, he', hb.continuousAt.eventually_ne hn] with y hy hy' hny
    unfold r
    rw [Pi.mul_apply, hy, hy', smul_eq_mul, smul_eq_mul, mul_sub, mul_assoc,
      mul_div_cancel₀ _ hny, mul_comm c]
  refine ⟨c, ?_⟩
  rw [analyticOrderAt_congr e, analyticOrderAt_mul hg ar, hd]
  have hp : analyticOrderAt r z ≠ 0 :=
    fun h => (ar.analyticOrderAt_eq_zero.mp h) (sub_self _)
  cases he'' : analyticOrderAt r z with
  | top => simp
  | coe m =>
      rw [← ENat.natCast_add, ENat.natCast_lt_natCast]
      have : m ≠ 0 := fun h => hp (by rw [he'', h, Nat.cast_zero])
      omega

lemma spot_residue {τ : ℍ} (h : spot τ x ≤ 1) :
    ∃ c, spot τ (x - constX c) < 1 := by
  rcases h.lt_or_eq with hs | hs
  · exact ⟨0, by rw [map_zero, sub_zero]; exact hs⟩
  obtain ⟨a,b,ha,hb,bn,rfl⟩ := light_surj x
  obtain ⟨n,hn,_⟩ := hb.spot_pow bn τ
  have bp := (spot τ).pos bn
  rw [map_div₀, div_eq_one_iff_eq bp.ne', ha.spot_eq, hb.spot_eq,
    fade_strictAnti.injective.eq_iff, hn] at hs
  obtain ⟨c,hc⟩ := order_step (an ha.holo τ) (an hb.holo τ) hs hn
  have l := (Light.const c).mul hb
  refine ⟨c, ?_⟩
  rw [div_sub' bn, map_div₀, div_lt_one bp, hb.spot_eq, hn, mul_comm b,
    (ha.sub l).spot_eq, fade_strictAnti.lt_iff_gt, ha.face_sub l,
    (Light.const c).face_mul hb, face_const]
  exact hc

/-- Base parameters on the projective line. -/
def pin : Option ℂ → X
  | none => jX⁻¹
  | some c => jX - constX c

lemma jX_ne : jX ≠ 0 := fun e => jX_transc (e.symm ▸ isAlgebraic_zero)

lemma pin_ne : ∀ a, pin a ≠ 0
  | none => inv_ne_zero jX_ne
  | some _ => sub_ne_zero.mpr fun e =>
      jX_transc (e.symm ▸ isAlgebraic_algebraMap _)

lemma pin_full : ∀ a, pin a ∈ full 1
  | none => inv_mem jX_full
  | some _ => sub_mem jX_full (constX_mem_full ..)

lemma far_pin : far (pin none) < 1 := by
  rw [pin, map_inv₀, far_jX]
  exact tint_lt

lemma spot_pin (τ : ℍ) : spot τ (pin (some (j τ))) < 1 := by
  rw [pin, (jX_light.sub (Light.const _)).spot_lt, jX_light.face_sub (Light.const _),
    face_jX, face_const, Pi.sub_apply, sub_self]

lemma spot_place (τ : ℍ) : XPlace (spot τ) where
  nonarch := spot_nonarch τ
  trivial c hc := by rwa [(Light.const c).spot_one, face_const]
  nontriv := ⟨(pin (some (j τ)))⁻¹, by
    rw [map_inv₀, one_lt_inv₀ ((spot τ).pos (pin_ne _))]
    exact spot_pin τ⟩

/-- A chosen place above each base point. -/
def anchor : Option ℂ → AbsoluteValue X ℝ
  | none => far
  | some c => spot (j_surj c).choose

lemma anchor_pin : ∀ a, anchor a (pin a) < 1
  | none => far_pin
  | some c => by simpa only [anchor, (j_surj c).choose_spec] using spot_pin (j_surj c).choose

lemma anchor_place : ∀ a, XPlace (anchor a)
  | none => far_place
  | some _ => spot_place _

lemma anchor_residue {a} (h : anchor a x ≤ 1) : ∃ c, anchor a (x - constX c) < 1 := by
  cases a with
  | none => exact ⟨_, far_sub_coeff h⟩
  | some _ => exact spot_residue h

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
