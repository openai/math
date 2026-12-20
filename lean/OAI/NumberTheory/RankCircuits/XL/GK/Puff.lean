module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Width
public import OAI.NumberTheory.RankCircuits.XL.GK.Ink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

def puff (N : ℕ) [NeZero N] : ℂ⟦X⟧ →+* Series :=
  (widen N).toRingHom.comp (algebraMap _ (ℂ⸨X⸩))

variable {N M : ℕ} [NeZero N] [NeZero M]

lemma puff_apply (G : ℂ⟦X⟧) : puff N G = widen N (G : ℂ⸨X⸩) := rfl

lemma puff_coeff (G : ℂ⟦X⟧) (i : ℕ) :
    (puff N G).coeff (i/N) = coeff i G := by
  rw [puff_apply, ← Int.cast_natCast (R := ℚ), ← expn_apply,widen_coeff]
  simp

lemma puff_out (G : ℂ⟦X⟧) {r : ℚ} (h : ¬ ∃ i : ℕ, r = i/N) :
    (puff N G).coeff r = 0 := by
  rw [puff_apply]
  by_cases hr : r ∈ Set.range (expn N)
  · obtain ⟨i,rfl⟩ := hr
    rw [widen_coeff]
    cases i with
    | ofNat i => exact False.elim (h ⟨i, by simp [expn_apply]⟩)
    | negSucc i => rw [PowerSeries.coeff_coe, ite_eq_left (by omega)]
  · exact widen_out _ hr


lemma puff_inj : Function.Injective (puff N) := by
  intro x y h
  ext i
  rw [← puff_coeff (N:=N), h,puff_coeff]

lemma puff_C (c : ℂ) : puff N (C c) = HahnSeries.C c := by
  rw [puff_apply,coe_C,widen_C]

lemma puff_expand_coeff {a : ℚ} (ha : a ≠ 0) (d : ℕ+)
    (hd : a / N = (d:ℚ) / M) (G : ℂ⟦X⟧) (r : ℚ) :
    (puff M (expand d.val d.pos.ne' G)).coeff (a*r) =
      (puff N G).coeff r := by
  have e (i : ℕ) : a*((i:ℚ)/N) = ((d.val*i:ℕ):ℚ)/M := by
    rw [Nat.cast_mul]
    linear_combination (i:ℚ)*hd
  by_cases h : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h
    rw [e,puff_coeff,puff_coeff,coeff_expand,ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ d.pos]
  rw [puff_out G h]
  by_cases h' : ∃ j : ℕ, a*r = j/M
  · obtain ⟨j,ej⟩ := h'
    rw [ej,puff_coeff,coeff_expand,ite_eq_right]
    rintro ⟨i,rfl⟩
    exact h ⟨i, mul_left_cancel₀ ha (by rw [ej,e])⟩
  · exact puff_out _ h'

lemma puff_expand (d : ℕ+) (G : ℂ⟦X⟧) :
    puff (N*d) (expand d.val d.pos.ne' G) = puff N G := by
  ext r
  simpa only [one_mul] using
    puff_expand_coeff (N:=N) (M:=N*d) one_ne_zero d
      (by push_cast; field_simp) G r

lemma puff_map (σ : ℂ →+* ℂ) (G : ℂ⟦X⟧) (r : ℚ) :
    (puff N (PowerSeries.map σ G)).coeff r = σ ((puff N G).coeff r) := by
  by_cases h : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h; rw [puff_coeff,puff_coeff,coeff_map]
  · rw [puff_out _ h,puff_out _ h,map_zero]

lemma puff_based {L : Subfield ℂ} {G : ℂ⟦X⟧} (h : G ∈ ink L.toSubring) {f : X}
    (hf : qxp f = puff N G) : f ∈ based L := by
  rw [mem_based,hf]
  intro r
  by_cases h' : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h'
    rw [puff_coeff]
    exact mem_ink.mp h i
  · rw [puff_out _ h']
    exact zero_mem _

end OAI.NumberTheory.RankCircuits.XL.GK
