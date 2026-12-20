module
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.Place.Complete

/-! # Simultaneous approximation at a single prime -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op.Approx
open OAI.NumberTheory.RankCircuits Divisor Module Filter

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

section
variable {T : Type} [Zero T]

private def fill (f : VPlace K p → T) (x : T) : Place K → T
  | .arch _ => x
  | .fin ⟨q,v⟩ => if h : q = p then f (VPlace.mk (h ▸ v)) else 0

variable (f : VPlace K p → T) (x : T)

private theorem fill_zero : ∀ᶠ v in cofinite, fill f x v = 0 := by
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [eventually_cofinite_ne p] with q h v
  simp [fill, h]

private theorem fill_eq {v w : Place K} (h : v.abs = w.abs) :
    fill f x v = fill f x w := by
  rcases v with v|v <;> rcases w with w|w
  · rfl
  · exact (arch_fin_ne v w h).elim
  · exact (arch_fin_ne w v h.symm).elim
  change v.av = w.av at h
  have e : v.1 = w.1 := FinPlace.prime_eq (by rw [h]; exact .refl _)
  obtain ⟨q,v⟩ := v; obtain ⟨r,w⟩ := w
  cases e
  by_cases hq : q = p
  · subst q
    have he : VPlace.mk v = VPlace.mk w := VPlace.mk_eq_mk.mpr fun y => DFunLike.congr_fun h y
    simp [fill, he]
  · simp [fill, hq]

end

private theorem fill_psum (r : VPlace K p → ℝ) (x : ℝ) :
    psum (fill (fun v => -r v) x) = x - ∑ v, v.weight * r v := by
  rw [psum_finite {p}, VPlace.sum_weight_mul]
  · simp [fill, Arch, FinEmb, NumberField.Embeddings.card, add_div,
      neg_div, Module.finrank_pos.ne', sub_eq_add_neg]
  · intro q h v
    simp only [Finset.mem_singleton] at h
    simp [fill, h]

theorem approx (r : VPlace K p → ℝ) (t : VPlace K p → K) (c : ℝ)
    (hr : ∀ u, 0 ≤ r u)
    (he : ∀ v : FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r (VPlace.mk v)))
    (ht : ∀ v : FinEmb K p, ‖v (t (VPlace.mk v))‖ ≤ 1)
    (hc : adelicCost K + ∑ v, v.weight * r v ≤ c) :
    ∃ x : K, x ≠ 0 ∧ IsIntegral ℤ x ∧ (∀ v : Arch K, ‖v x‖ ≤ Real.exp c) ∧
      ∀ v : FinEmb K p, ‖v (x - t (VPlace.mk v))‖ ≤ Real.exp (-r (VPlace.mk v)) := by
  let d : Divisor K :=
    { val := fill (fun v => -r v) c
      cofinite := fill_zero _ _
      consistent := fill_eq _ _
      realized := by
        rintro ⟨q,v⟩
        by_cases h : q = p
        · subst q; simpa [fill] using he v
        · exact ⟨1, by simp [fill, h]⟩ }
  have hd : adelicCost K ≤ d.deg := by
    change _ ≤ psum (fill (fun v => -r v) c)
    rw [fill_psum]
    exact le_sub_iff_add_le.mpr hc
  obtain ⟨x,hx,h⟩ := AdFrame.approx d hd (fill t 0) (fill_zero ..) (fill_eq t 0)
  have hv (v : FinEmb K p) :
      ‖v (x - t (VPlace.mk v))‖ ≤ Real.exp (-r (VPlace.mk v)) := by
    simpa [d, fill] using h (.fin ⟨p,v⟩)
  refine ⟨x,hx,integral_of_fin ?_, fun v => by simpa [d, fill] using h (.arch v), hv⟩
  intro q v
  by_cases he : q = p
  · subst q
    rw [←sub_add_cancel x (t (VPlace.mk v)), map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hv v).trans ?_) (ht v))
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hr _))
  · simpa [d, fill, he] using h (.fin ⟨q,v⟩)

end OAI.NumberTheory.ShaFiniteness.Op.Approx
