module

public import OAI.NumberTheory.Langlands.Place
public import OAI.NumberTheory.Langlands.Tensor.CalculusChange
import OAI.NumberTheory.Langlands.PlacesBasic

/-! # Tariffs and local heights -/

noncomputable section

public section

open Filter

namespace OAI.NumberTheory.Langlands
open Tensor

namespace Tensor.Tariff

variable {K L : Type} [Field K] [Field L]

theorem side_eq (τ : Tariff K) : τ.side = if 1 < τ.abs 2 then τ.scale/2 else 0 := by
  cases τ with
  | finite v hv =>
    have : v 2 ≤ 1 := by simpa only [one_add_one_eq_two,map_one,sup_idem] using hv 1 1
    exact (ite_eq_right (not_lt.mpr this)).symm
  | infinite σ =>
    have : 1 < ‖σ 2‖ := by rw [map_ofNat]; norm_num
    exact (ite_eq_left this).symm

theorem compatible_of_abs' {τ : Tariff K} {ν : Tariff L} {f : K →+* L}
    (hc : ν.scale = τ.scale) (ha : ∀ x, ν.abs (f x) = τ.abs x) :
    τ.Compatible ν f := by
  refine compatible_of_abs ?_ hc ha
  rw [side_eq,side_eq,← ha,map_ofNat,hc]

theorem vecNorm_pos (τ : Tariff K) {α} [Finite α] {t : α → K} (ht : t ≠ 0) :
    0 < τ.vecNorm t := by
  rw [← size_vec, ← τ.size_bot, τ.strictMono_size.lt_iff_lt,
    bot_lt_iff_ne_bot, Ne, τ.vec_eq_bot]
  exact ht

end Tensor.Tariff

namespace Place

variable {K L : Type} [Field K] [NumberField K] [Field L] (v : Place K)

@[simp] theorem tariffAt_abs (c) (hc) (x) : (v.tariffAt c hc).abs x = v.abv x := by
  cases v
  · rfl
  · exact NumberField.InfinitePlace.norm_embedding_eq ..

@[simp] theorem tariff_abs (x) : v.tariff.abs x = v.abv x :=
  tariffAt_abs ..

@[simp] theorem tariffAt_scale (c) (hc) : (v.tariffAt c hc).scale = c := by cases v <;> rfl

@[simp] theorem tariff_scale : v.tariff.scale = 1 := tariffAt_scale ..

theorem tariff_charge (x) : v.tariff.charge x = wlog (v.abv x) := by simp [Tariff.charge]

theorem tariff_charge' {x} (hx : x ≠ 0) :
    v.tariff.charge x = Real.log (v.abv x) := by
  rw [tariff_charge,wlog_pos_arg (v.abv.pos hx)]

theorem tariffAt_eq (c) (hc) : v.tariffAt c hc = v.tariff.times c hc := by
  cases v <;> simp [tariff,tariffAt,Tariff.times]

theorem tariffAt_compatible {τ : Tariff L} {f : K →+* L}
    (ha : ∀ x, τ.abs (f x) = v.abv x) :
    (v.tariffAt τ.scale τ.scale_pos).Compatible τ f :=
  Tariff.compatible_of_abs' (by simp) (fun _ => by rw [tariffAt_abs,ha])

variable {α β : Type} [Finite α] [Finite β] {t : α → K}

theorem tariff_vec (ht : t ≠ 0) :
    v.tariff.vec t = v.logF t := by
  simp [Tariff.vec,wlog_pos_arg (v.tariff.vecNorm_pos ht),logF]

@[simp] theorem logF_zero : v.logF (0 : α → K) = 0 := by
  simp [logF,← v.tariff.size_vec]

theorem logF_eq (t : α → K) :
    v.logF t = (v.tariff.vec t).unbotD 0 := by
  by_cases h : t = 0
  · simp [h]
  · rw [tariff_vec v h]
    rfl

theorem tariffAt_vec (ht : t ≠ 0) (c) (hc) :
    (v.tariffAt c hc).vec t = ↑(c * v.logF t) := by
  rw [tariffAt_eq, Tariff.times_vec,tariff_vec v ht,WithBot.coe_mul]

theorem vec_comp {τ : Tariff L} {f : K →+* L}
    (ha : ∀ x, τ.abs (f x) = v.abv x) (ht : t ≠ 0) :
    τ.vec (f ∘ t) = ↑(τ.scale * v.logF t) := by
  rw [(v.tariffAt_compatible ha).vec,tariffAt_vec v ht]

theorem logF_outer {u : β → K} (ht : t ≠ 0) (hu : u ≠ 0) :
    v.logF (outer t u) = v.logF t + v.logF u := by
  rw [logF_eq,Tariff.vec_outer,v.tariff_vec ht,v.tariff_vec hu,← WithBot.coe_add]
  rfl

theorem logF_tpow (ht : t ≠ 0) (n) :
    v.logF (tpow t n) = n * v.logF t := by
  rw [logF_eq,Tariff.vec_pow,v.tariff_vec ht,← WithBot.coe_natCast,← WithBot.coe_mul]
  rfl

theorem log_le_logF (i) (h : t i ≠ 0) :
    Real.log (v.abv (t i)) ≤ v.logF t := by
  have ht : t ≠ 0 := Function.ne_iff.mpr ⟨i,h⟩
  rw [← WithBot.coe_le_coe,← tariff_charge' v h,← tariff_vec v ht]
  exact v.tariff.charge_le_vec t i

theorem eventually_logF_eq_zero (t : α → K) :
    ∀ᶠ v : Place K in cofinite, v.logF t = 0 := by
  by_cases ht : t = 0
  · simp [ht]
  have h : ∀ᶠ v : Place K in cofinite, ∀ i, t i ≠ 0 → v.abv (t i) = 1 := by
    simp only [eventually_all]
    exact fun _ h => eventually_abv_eq_one h
  have k : ∀ᶠ v : Place K in cofinite, v.tariff.side = 0 :=
    eventually_iff_finite.mpr (Eventually.of_forall fun _ => rfl)
  filter_upwards [h,k] with v hv hs
  refine le_antisymm ?_ ?_
  · rw [← WithBot.coe_le_coe, ← tariff_vec v ht, v.tariff.vec_le_nonarch hs]
    intro i
    by_cases hi : t i = 0
    · simp [hi]
    · rw [tariff_charge,hv i hi,wlog_one,WithBot.coe_zero]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    simpa [hv i hi] using v.log_le_logF i hi

theorem finite_support_logF (t : α → K) :
    (Function.support fun v : Place K => v.logF t).Finite :=
  eventually_logF_eq_zero t

end Place

namespace FinPlace

variable {K α : Type} [Field K] [NumberField K] (v : FinPlace K)
  [Finite α] {t : α → K}

theorem logF_nonpos_iff :
    v.toPlace.logF t ≤ 0 ↔ ∀ i, v.toPlace.abv (t i) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [← WithBot.coe_le_coe, ← Place.tariff_vec _ ht,
    v.toPlace.tariff.vec_le_nonarch rfl]
  simp only [Place.tariff_charge,wlog_le_iff,wexp_coe,Real.exp_zero]

end FinPlace
end OAI.NumberTheory.Langlands
