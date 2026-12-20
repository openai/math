module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.X

/-!
# Push Laurent expansions into a common field

Compatibility with change of width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

variable {M N : ℕ} [NeZero N] [NeZero M]

lemma widen_C (c : ℂ) :
    widen N (HahnSeries.C c) = HahnSeries.C c :=
  (widen N).commutes c

lemma widen_coeff (s : ℂ⸨X⸩) (i : ℤ) :
    (widen N s).coeff (expn N i) = s.coeff i :=
  HahnSeries.embDomain_coeff

lemma widen_out (s : ℂ⸨X⸩) {r : ℚ} (h : r ∉ Set.range (expn N)) :
    (widen N s).coeff r = 0 :=
  HahnSeries.embDomain_of_notMem_range h

lemma widen_orderTop (s : ℂ⸨X⸩) :
    (widen N s).orderTop = WithTop.map (expn N) s.orderTop :=
  HahnSeries.orderTop_embDomain

lemma widen_expand (s : ℂ⸨X⸩) (d : ℕ+) :
    widen (N * d) (LaurentSeries.expand d s) = widen N s := by
  have e (i : ℤ) : expn (N * d) (d * i) = expn N i := by
    simp only [expn_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_comm (N : ℚ), mul_div_mul_left _ _ (by positivity)]
  ext r
  by_cases hr : r ∈ Set.range (expn N)
  · obtain ⟨i, rfl⟩ := hr
    rw [widen_coeff s, ← e, widen_coeff, LaurentSeries.coeff_expand_mul]
  rw [widen_out s hr]
  by_cases hr' : r ∈ Set.range (expn (N * d))
  · obtain ⟨i, rfl⟩ := hr'
    rw [widen_coeff]
    apply LaurentSeries.coeff_expand_of_not_dvd
    rintro ⟨j, rfl⟩
    exact hr ⟨j, (e j).symm⟩
  exact widen_out _ hr'

lemma widen_order (s : ℂ⸨X⸩) : (widen N s).order = expn N s.order := by
  by_cases hs : s = 0
  · simp [hs]
  apply WithTop.coe_eq_coe.mp
  rw [HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero _).mpr hs),
    widen_orderTop, ← HahnSeries.order_eq_orderTop_of_ne_zero hs, WithTop.map_coe]

lemma widen_map (σ : ℂ →+* ℂ) (s : ℂ⸨X⸩) :
    widen N (LaurentSeries.mapHom σ s) = mapH σ (widen N s) := by
  ext r
  rw [coeff_mapH]
  by_cases hr : r ∈ Set.range (expn N)
  · obtain ⟨i, rfl⟩ := hr
    rw [widen_coeff, widen_coeff, LaurentSeries.coeff_mapHom]
  rw [widen_out _ hr, widen_out s hr, map_zero]

lemma widen_eq {f : ℍ → ℂ} {s t : ℂ⸨X⸩}
    (hs : HasExpansion N f s) (ht : HasExpansion M f t) :
    widen N s = widen M t := by
  have up {L D : ℕ} [NeZero L] [NeZero D] {u} (h : HasExpansion L f u)
      (d : L ∣ D) :
      widen D (expansion D f) = widen L u := by
    obtain ⟨d, rfl⟩ := d
    let e : ℕ+ := ⟨d, Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (L*d)))⟩
    exact (congrArg (widen (L * e)) (h.expand e).eq).trans (widen_expand _ _)
  exact (up hs (dvd_mul_right N M)).symm.trans (up ht (dvd_mul_left ..))

lemma widen_lead (s : ℂ⸨X⸩) : (widen N s).leadingCoeff = s.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, widen_order, widen_coeff]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
