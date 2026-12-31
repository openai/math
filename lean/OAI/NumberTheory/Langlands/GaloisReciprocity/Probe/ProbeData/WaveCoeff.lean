module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.WavePair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Coeff
import OAI.NumberTheory.Langlands.CMSqrt

/-!
# Coefficient normalization, local constancy and CM
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open scoped ComplexConjugate

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}

private lemma pivotScalar_spec (ι : QpBar ℓ ≃+* ℂ) {I : Type} [Fintype I]
    {z : I → ℂ} (h : ∃ i, z i ≠ 0) :
    pivotScalar ι z ≠ 0 ∧ ‖fun i => ι.symm (pivotScalar ι z * z i)‖ = 1 := by
  obtain ⟨i, hi⟩ := h
  have : Nonempty I := ⟨i⟩
  have hm : ∃ k, ∀ j, ‖ι.symm (z j)‖ ≤ ‖ι.symm (z k)‖ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ι.symm (z j)‖)
      Finset.univ_nonempty
    exact ⟨k, fun j => hk j (Finset.mem_univ _)⟩
  let k := hm.choose
  have hk : 0 < ‖ι.symm (z k)‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr ((map_ne_zero_iff _ ι.symm.injective).mpr hi))
      (hm.choose_spec i)
  have hz : z k ≠ 0 := by
    intro e
    rw [e, map_zero, norm_zero] at hk
    exact lt_irrefl _ hk
  have hp : pivotScalar ι z = (z k)⁻¹ := by rw [pivotScalar, dite_eq_left hm]
  rw [hp]
  refine ⟨inv_ne_zero hz, le_antisymm ?_ ?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [map_mul, map_inv₀, norm_mul, norm_inv, inv_mul_le_iff₀ hk, mul_one]
    exact hm.choose_spec j
  · have := norm_le_pi_norm (fun j => ι.symm ((z k)⁻¹ * z j)) k
    rwa [inv_mul_cancel₀ hz, map_one, norm_one] at this

private lemma Basic.exists_conj_wave_ne (h : d.Basic) (p : Bool) (g : S) :
    ∃ i, conj (d.wave p g i) ≠ 0 := by
  simpa using h.exists_wave_ne p g

lemma Basic.coldScalar_ne (h : d.Basic) (p : Bool) (g : S) : d.coldScalar p g ≠ 0 :=
  (pivotScalar_spec ι (h.exists_wave_ne p g)).1

lemma Basic.hotScalar_ne (h : d.Basic) (p : Bool) (g : S) : d.hotScalar p g ≠ 0 :=
  (pivotScalar_spec ι (z := fun i => conj (d.wave (!p) g i))
    (h.exists_conj_wave_ne (!p) g)).1

lemma Basic.coldCoeff_unit (h : d.Basic) (p : Bool) (g : S) :
    ‖fun i => ι.symm (d.coldCoeff p g i)‖ = 1 :=
  (pivotScalar_spec ι (h.exists_wave_ne p g)).2

lemma Basic.hotCoeff_unit (h : d.Basic) (p : Bool) (g : S) :
    ‖fun i => ι.symm (d.hotCoeff p g i)‖ = 1 :=
  (pivotScalar_spec ι (z := fun i => conj (d.wave (!p) g i))
    (h.exists_conj_wave_ne (!p) g)).2

lemma wave_eq (p : Bool) {g g' : S} (hx : d.x g = d.x g') (hy : d.y g = d.y g') :
    d.wave p g = d.wave p g' := by
  funext i
  rw [wave, wave, hx, hy]

lemma coldCoeff_eq (p : Bool) {g g' : S} (hx : d.x g = d.x g') (hy : d.y g = d.y g') :
    d.coldCoeff p g = d.coldCoeff p g' := by
  funext i
  rw [coldCoeff, coldCoeff, coldScalar, coldScalar, wave_eq p hx hy]

lemma hotCoeff_eq (p : Bool) {g g' : S} (hx : d.x g = d.x g') (hy : d.y g = d.y g') :
    d.hotCoeff p g = d.hotCoeff p g' := by
  funext i
  rw [hotCoeff, hotCoeff, hotScalar, hotScalar, wave_eq (!p) hx hy]

lemma Basic.lc_wave (h : d.Basic) (p : Bool) : IsLocallyConstant (d.wave p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [h.lc_x.eventually_eq g, h.lc_y.eventually_eq g] with _ hx hy
  exact wave_eq p hx hy

lemma Basic.lc_coldScalar (h : d.Basic) (p : Bool) : IsLocallyConstant (d.coldScalar p) :=
  (h.lc_wave p).comp (pivotScalar ι)

lemma Basic.lc_hotScalar (h : d.Basic) (p : Bool) : IsLocallyConstant (d.hotScalar p) :=
  (h.lc_wave (!p)).comp (fun z => pivotScalar ι (fun i => conj (z i)))

lemma Basic.lc_coldCoeff (h : d.Basic) (p : Bool) : IsLocallyConstant (d.coldCoeff p) :=
  ((h.lc_coldScalar p).prodMk (h.lc_wave p)).comp (fun z i => z.1 * z.2 i)

lemma Basic.lc_hotCoeff (h : d.Basic) (p : Bool) : IsLocallyConstant (d.hotCoeff p) :=
  ((h.lc_hotScalar p).prodMk (h.lc_wave (!p))).comp (fun z i => z.1 * conj (z.2 i))

lemma Coeff.cm_wave (h : d.Coeff) (p : Bool) (g : S) (i) :
    d.wave p g i ∈ maximalCM ℂ := by
  have h2 : (Real.sqrt 2 : ℂ) ∈ maximalCM ℂ := by simpa using sqrt_natCast_mem_maximalCM 2
  rw [wave]
  apply (maximalCM ℂ).div_mem _ (sqrt_natCast_mem_maximalCM _)
  apply (maximalCM ℂ).div_mem _ h2
  cases i with
  | inl i => exact h.cm_x _ _
  | inr j =>
    cases p
    · exact (maximalCM ℂ).neg_mem (h.cm_y _ _)
    · exact h.cm_y _ _

private lemma pivotScalar_mem {I : Type} (ι : QpBar ℓ ≃+* ℂ) {z : I → ℂ}
    (h : ∀ i, z i ∈ maximalCM ℂ) : pivotScalar ι z ∈ maximalCM ℂ := by
  rw [pivotScalar]
  split
  · exact (maximalCM ℂ).inv_mem (h _)
  · exact (maximalCM ℂ).one_mem

lemma Coeff.cm_coldScalar (h : d.Coeff) (p : Bool) (g : S) :
    d.coldScalar p g ∈ maximalCM ℂ :=
  pivotScalar_mem ι (h.cm_wave p g)

lemma Coeff.cm_hotScalar (h : d.Coeff) (p : Bool) (g : S) :
    d.hotScalar p g ∈ maximalCM ℂ :=
  pivotScalar_mem ι (fun i =>
    map_mem_maximalCM (starRingEnd ℂ) (h.cm_wave (!p) g i))

lemma Coeff.cm_coldCoeff (h : d.Coeff) (p : Bool) (g : S) (i) :
    d.coldCoeff p g i ∈ maximalCM ℂ :=
  (maximalCM ℂ).mul_mem (h.cm_coldScalar _ _) (h.cm_wave _ _ _)

lemma Coeff.cm_hotCoeff (h : d.Coeff) (p : Bool) (g : S) (i) :
    d.hotCoeff p g i ∈ maximalCM ℂ :=
  (maximalCM ℂ).mul_mem (h.cm_hotScalar _ _)
    (map_mem_maximalCM (starRingEnd ℂ) (h.cm_wave _ _ _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
