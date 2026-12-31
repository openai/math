module

public import OAI.NumberTheory.Langlands.GRH
public import OAI.NumberTheory.Langlands.EulerData.ResidueTheory.ResidueAPI
public import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-!
# A weak spectral criterion for GRH
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands


open scoped ContDiff
open Complex Explicit

/-- The polar weights have nonnegative real parts. No sign hypothesis on the spectrum. -/
def WeakSpectrum (E : (ℝ → ℂ) → ℂ) : Prop :=
  ∃ (p : Multiset (ℂ × ℂ)) (w : ℝ → ℂ), (∀ i ∈ p, 0 ≤ i.2.re) ∧
    Summable (fun t ↦ ‖w t‖ / (1 + |t|) ^ 2) ∧
    ∀ h, ContDiff ℝ ∞ h → HasCompactSupport h →
      HasSum (fun t ↦ w t * angFT h t) (E h - polarTerm p h)

namespace WeakSpectrum

variable {E E' : (ℝ → ℂ) → ℂ}

theorem congr (h : WeakSpectrum E) (e : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
    E f = E' f) : WeakSpectrum E' := by
  obtain ⟨p,w,hp,hw,ht⟩ := h
  refine ⟨p,w,hp,hw,fun f hd hc ↦ ?_⟩
  rw [← e f hd hc]
  exact ht f hd hc

theorem zero : WeakSpectrum 0 := by
  refine ⟨0, 0, by simp, by simp, ?_⟩
  simp [polarTerm, hasSum_zero]

theorem add (h : WeakSpectrum E) (h' : WeakSpectrum E') : WeakSpectrum (E + E') := by
  obtain ⟨p,w,hp,hw,ht⟩ := h
  obtain ⟨p',w',hp',hw',ht'⟩ := h'
  refine ⟨p+p',w+w', ?_, ?_, ?_⟩
  · exact fun i hi ↦ (Multiset.mem_add.mp hi).elim (hp i) (hp' i)
  · refine Summable.of_nonneg_of_le (fun t ↦ by positivity) ?_ (hw.add hw')
    intro t; rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le ..) (by positivity)
  · intro f hd hc
    simp only [Pi.add_apply, add_mul, polarTerm, Multiset.map_add, Multiset.sum_add]
    rw [add_sub_add_comm]
    exact (ht f hd hc).add (ht' f hd hc)

theorem grh [EulerData.ResidueTheory]
    {F : Type} [Field F] [NumberField F] {D : EulerData F} {ε : ℂˣ}
    (hs : WeakSpectrum D.trace) (hc : D.HasContinuation) (he : D.HasFE ε) : D.GRH := by
  classical
  refine ⟨hc, fun s hs' ↦ ?_⟩
  obtain ⟨p,w,hp,hw,ht⟩ := hs
  have h := EulerData.ResidueTheory.readout hc he p w ⟨2,hw⟩
    (fun f hd hk ↦ by rw [(ht f hd hk).tsum_eq, add_sub_cancel]) (s - 1/2)
  by_contra hne
  rw [add_sub_cancel, ite_eq_right (by simpa [sub_eq_zero] using hne), add_zero] at h
  have pos : (0 : ℝ) ≤ (-(D.completed.ord s : ℂ)).re := by
    rw [h]
    change 0 ≤ Complex.reAddGroupHom _
    rw [map_multiset_sum, Multiset.map_map]
    apply Multiset.sum_nonneg
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
    simp only [Function.comp_apply]
    split
    · exact hp i hi
    · exact le_rfl
  rw [neg_re,intCast_re,neg_nonneg] at pos
  exact hs'.not_ge (by exact_mod_cast pos)

open MeasureTheory

theorem of_frequency (p : Multiset (ℂ × ℂ)) (hp : ∀ i ∈ p, 0 ≤ i.2.re)
    {Z : Measure ℝ} (hz : FrequencyBound Z)
    (h : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
      E f = polarTerm p f - ∫ t, angFT f t ∂Z) :
    WeakSpectrum E := by
  refine ⟨p,fun t ↦ -(Z.real {t} : ℂ),hp,?_,fun f hf hc ↦ ?_⟩
  · simpa [abs_of_nonneg measureReal_nonneg] using hz.summable_weight
  · rw [h f hf hc, sub_sub_cancel_left]
    simpa only [real_smul, neg_mul] using (hz.hasSum_integral (hz.integrable_angFT hf hc)).neg

end WeakSpectrum

end OAI.NumberTheory.Langlands.HeckeLFunctions
