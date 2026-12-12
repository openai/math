module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Algorithm
public import OAI.NumberTheory.Transcendence.Eff.Galois
public import OAI.NumberTheory.Transcendence.Eff.External

/-!
# Coverage of the input representation and general-purpose output formatting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations

open Set Filter Topology

open Function Effective

theorem surjective_decodeReal :
    Surjective (fun p : RealCode => (⟨p.1, decodeReal p⟩ : Σ n, Presentation n)) := by
  rintro ⟨n, cs, num, den⟩
  have h := surjective_decodePoly _ n surjective_decodeAlg
  have h' : Surjective (fun t : _ × Bool => (decodePoly decodeAlg n t.1, t.2)) := by
    rintro ⟨x, y⟩
    obtain ⟨t, rfl⟩ := h x
    exact ⟨(t, y), rfl⟩
  obtain ⟨cs, rfl⟩ := h'.list_map.list_map cs
  obtain ⟨num, rfl⟩ := h num
  obtain ⟨den, rfl⟩ := h den
  exact ⟨(n, cs, num, den), rfl⟩

theorem realCode_of_isRealPeriod {x : ℝ} (h : IsRealPeriod x) :
    ∃ p, (decodeReal p).Valid ∧ (decodeReal p).value = x := by
  obtain ⟨n, p, h⟩ := h
  obtain ⟨z, hz⟩ := surjective_decodeReal ⟨n, p⟩
  cases hz
  exact ⟨z, h⟩

theorem base_some (l : List ComplexCode) :
    base (some l) = genField (l.map decodeComplex) := rfl

lemma exists_genField_iff (K : IntermediateField ℚ ℂ) :
    (∃ l, genField l = K) ↔ FiniteDimensional ℚ K := by
  constructor
  · rintro ⟨l, rfl⟩; infer_instance
  · intro h
    have := NumberField.of_module_finite ℚ K
    obtain ⟨l, hl⟩ := exists_genField K
    exact ⟨l, hl.symm⟩

theorem assemblyStepCoverage (desc : RingDescription) : Coverage := by
  refine ⟨surjective_decodeAlg, surjective_decodeComplex, fun K => ?_, surjective_decodeReal, fun z => ?_⟩
  · rw [← exists_genField_iff]
    simp only [base_some]
    exact surjective_decodeComplex.list_map.exists
  · rw [desc]
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨x, hx, ex⟩ := realCode_of_isRealPeriod hx
      obtain ⟨y, hy, ey⟩ := realCode_of_isRealPeriod hy
      exact ⟨(x, y), by simp [period, hx, hy, ex, ey]⟩
    · rintro ⟨p, h⟩
      unfold period at h
      split at h <;> cases h
      rename_i h
      exact ⟨⟨_, _, h.1, rfl⟩, ⟨_, _, h.2, rfl⟩⟩

set_option synthInstance.maxSize 1000

lemma printCoeff :
    Can (ALL K : IntermediateField ℚ ℂ, INPUT r : K,
      FIND z, decodeIn K z = r ∧ (decodeComplex z : ℂ) ∈ K) := by
  eff_intro K (r, hr)
  eff_change exactC r at hr
  eff_obtain z hz := hr
  eff_use z
  · eff
  · have h : (decodeComplex z : ℂ) ∈ K := hz.symm ▸ r.property
    exact ⟨by rw [decodeIn, dite_eq_left h]; exact Subtype.ext hz, h⟩

theorem assemblyStepBaseIO : BaseIO where
  parse := by
    eff_intro b
    eff_use b.map (List.map decodeComplex)
    · eff
    · cases b <;> rfl
  printPoly := by
    eff_intro K _ n
    eff_list_induction p ps ih
    · eff_use []
      · eff
      · simp
    · eff_obtain ts ht := ih
      eff_obtain t h := can_encodePoly_good _ _ (decodeIn K) (fun z => (decodeComplex z : ℂ) ∈ K) n p
      · eff_apply printCoeff
      · eff
      eff_use t :: ts
      · eff
      · simp only [List.map_cons, h.1, ht.2, and_true]
        intro u hu z hz
        rcases List.mem_cons.mp hu with rfl|hu
        · exact (h.2 z hz).1
        · exact ht.1 u hu z hz

end OAI.NumberTheory.Transcendence.KZ.Relations
