module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape

/-! Evaluating Burst output against a Tape budget -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst

variable {τ : Type*} {C : Ac} [Abel C] {X : C} {n : ℕ} {b : Burst τ X n}

/-- The tape made by all pulses. -/
@[expose] noncomputable def Reliable.tape (h : b.Reliable) : Tape τ X :=
  ⟨_, b.eval, h⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Reliable.tape_le (h : b.Reliable) {T : Tape τ X}
    (hw : ∀ i x, (fun t => b.pulse i t x) ∈ T) : h.tape ≤ T := by
  rintro _ ⟨x, rfl⟩
  have hs (s : Finset (Fin n)) : (fun t => ∑ i ∈ s, b.pulse i t (bipro.proj (fun _ => X) i x)) ∈ T := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact T.zero_mem
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact T.add_mem (hw i _) ih
  change (fun t => b.eval t x) ∈ T
  simpa [eval, bipro.desc_apply] using hs Finset.univ

lemma Reliable.cap_le [Measured C] [LengthComplete C] (h : b.Reliable) {T : Tape τ X}
    (hw : ∀ i x, (fun t => b.pulse i t x) ∈ T) (U : Sb X) :
    b.cap U ≤ (T.tests id (fun _ => U)).mass := by
  suffices h.tape.tests id (fun _ => U) ≤ T.tests id (fun _ => U) from Tape.mass_le this
  rw [Tape.le_tests_iff]
  intro f hf
  exact ⟨h.tape_le hw (Tape.tests_le _ _ _ hf), Tape.mem_of_tests hf⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
