module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionSeparate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close

/-!
# Maxwell construction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Lit

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma fixed [PrefixProjectionLaw] {r : Lights ι} (hr : NaturalPrefixActions r) {R : ℕ}
    (v : A (innerLabels ι R)) : ∀ n, bulb t r v ∈ fixedSet r n :=
  let h := fixedAllBody (A := A) (t := t) hr
  Set.mem_iInter.mp (h.geoconvex.projects h.closed.isComplete h.nonempty (warm t v)).mem

section
variable [ActionFacts] [TensorFacts] [FoldFacts]

lemma rmaxwell_fixed {x : StateSpace A t ι}
      (h : ∀ n, x ∈ fixedSet (realPrefixActions ι) n) : x.RMaxwell := by
  classical
  let := Fintype.ofFinite ι
  intro κ _ _ g
  exact Rotor.all_still (Rotor.realm_valid ι) (NaturalPrefixActions.real _) h g

lemma maxwell_fixed {x : StateSpace A t (ι × Bool)}
      (h : ∀ n, x ∈ fixedSet (complexPrefixActions ι) n) : x.Maxwell := by
  classical
  let := Fintype.ofFinite ι
  rw [Rotor.mx]
  intro κ _ _ g
  exact Rotor.all_still (Rotor.dream_valid ι) (NaturalPrefixActions.complex _) h g

variable [PrefixProjectionLaw]

lemma realMaxwell_isMaxwell {R : ℕ} (v : A (innerLabels ι R)) :
    (glow t v).RMaxwell := by
  exact rmaxwell_fixed (fixed (.real _) v)

lemma complexMaxwell_isMaxwell {R : ℕ} (v : A (innerLabels (ι × Bool) R)) :
    (complexMaxwell t v).Maxwell := by
  exact maxwell_fixed (fixed (.complex _) v)

end

section
variable [PrefixBoundLaw]

lemma realMaxwell_bounds (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v → MaxwellEstimates a C v (glow t v) := by
  obtain ⟨a,C,k⟩ := prefixProject_bounds (ι := ι) w
  exact ⟨a,C,fun hw _ _ hv => k hw (.real _) hv _ (.inl rfl)⟩

lemma complexMaxwell_bounds (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels (ι × Bool) R)}, Heats t v → MaxwellEstimates a C v (complexMaxwell t v) := by
  obtain ⟨a,C,k⟩ := prefixProject_bounds (ι := ι × Bool) w
  exact ⟨a,C,fun hw _ _ hv => k hw (.complex _) hv _ (.inl rfl)⟩

lemma localized_realMaxwell {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) :
    (glow t v).Localized := by
  obtain ⟨_,_,k⟩ := realMaxwell_bounds (ι := ι) t.width
  exact (k le_rfl hv).close.localized

lemma localized_complexMaxwell {R : ℕ} {v : A (innerLabels (ι × Bool) R)} (hv : Heats t v) :
    (complexMaxwell t v).Localized := by
  obtain ⟨_,_,k⟩ := complexMaxwell_bounds (ι := ι) t.width
  exact (k le_rfl hv).close.localized

end

section
variable [PrefixProjectionLaw]

lemma length_realMaxwell {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) :
    (glow t v).length = (warm t v).length := by
  exact participants_length (.real _) hv (.inl rfl)

lemma length_complexMaxwell {R : ℕ} {v : A (innerLabels (ι × Bool) R)} (hv : Heats t v) :
    (complexMaxwell t v).length = (warm t v).length := by
  exact participants_length (.complex _) hv (.inl rfl)

variable [WarmFacts]

lemma length_realMaxwell_le {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) :
    (glow t v).length ≤ (AmbientSpace.embed t v).length := by
  exact (length_realMaxwell hv).trans_le (length_warm hv)

lemma length_complexMaxwell_le {R : ℕ} {v : A (innerLabels (ι × Bool) R)} (hv : Heats t v) :
    (complexMaxwell t v).length ≤ (AmbientSpace.embed t v).length := by
  exact (length_complexMaxwell hv).trans_le (length_warm hv)
end

section
variable [MaxwellRealLaw]

lemma rmaxwell_marker : (marker A t).RMaxwell := by
  exact StateSpace.realMaxwell_isMaxwell _

variable [WarmFacts]

lemma localized_marker : (marker A t).Localized := by
  exact StateSpace.localized_realMaxwell (heats_step 0)
end

variable [MaxwellRealBound] [WarmFacts] [CoreFacts]

lemma marker_bounds (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w →
        (marker A t).Close a 1 ∧
        (marker A t).Tails a .low 0 ∧ (marker A t).Tails a .high 0 ∧
        dist (marker A t).val (AmbientSpace.step A t Unit 0) ≤ C ∧
        |(marker A t).length| ≤ C := by
  obtain ⟨a,C,p⟩ := StateSpace.realMaxwell_bounds (ι := Unit) w
  obtain ⟨K,q⟩ := close_bounds (ι := Unit) w a
  -- zero initial dist
  refine ⟨a,max C K,?_⟩
  intro A _ _ t hw
  have hv := heats_step (A := A) (t := t) (ι := Unit) 0
  obtain ⟨r,l,u,d⟩ := p hw hv
  have z := heats_dist hv
  norm_num at z l r
  refine ⟨r, l, u, d.trans (by rw [z]; simp), ?_⟩
  exact le_max_of_le_right (by simpa [marker] using (q hw r).1)

end Lit

theorem MaxwellRealLaw.of_prerequisites [ActionFacts] [TensorFacts] [FoldFacts] [PrefixProjectionLaw]
    [PrefixBoundLaw] [WarmFacts] : MaxwellRealLaw where
  rmaxwell_fixed := Lit.rmaxwell_fixed
  realMaxwell_isMaxwell := Lit.realMaxwell_isMaxwell
  localized_realMaxwell := Lit.localized_realMaxwell
  length_realMaxwell := Lit.length_realMaxwell
  length_realMaxwell_le := Lit.length_realMaxwell_le

theorem MaxwellComplexLaw.of_prerequisites [ActionFacts] [TensorFacts] [FoldFacts] [PrefixProjectionLaw]
    [PrefixBoundLaw] [WarmFacts] : MaxwellComplexLaw where
  maxwell_fixed := Lit.maxwell_fixed
  complexMaxwell_isMaxwell := Lit.complexMaxwell_isMaxwell
  localized_complexMaxwell := Lit.localized_complexMaxwell
  length_complexMaxwell := Lit.length_complexMaxwell
  length_complexMaxwell_le := Lit.length_complexMaxwell_le

theorem MaxwellRealBound.of_prerequisites [PrefixBoundLaw] : MaxwellRealBound where
  realMaxwell_bounds := Lit.realMaxwell_bounds

theorem MaxwellComplexBound.of_prerequisites [PrefixBoundLaw] : MaxwellComplexBound where
  complexMaxwell_bounds := Lit.complexMaxwell_bounds

theorem MarkerLaw.of_prerequisites [MaxwellRealLaw] [WarmFacts] : MarkerLaw where
  rmaxwell_marker := Lit.rmaxwell_marker
  localized_marker := Lit.localized_marker

theorem MarkerBoundLaw.of_prerequisites [MaxwellRealBound] [WarmFacts] [CoreFacts] : MarkerBoundLaw where
  marker_bounds := Lit.marker_bounds

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
