module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.Plaque.Geo.Track

/-!
# Joint labels for the one-slot arena

Joint labels contain a pair of one-slot labels coupled via a real offset.
The offset domain is fixed throughout a joint proof; masks select part
of this domain to define the relevant meter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands

namespace Jordan
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

private lemma eq (s : Set X) :
    Measure.pi (fun _ : Unit => μ) (Homeomorph.funUnique Unit X ⁻¹' s) = μ s :=
  (measurePreserving_piUnique (fun _ : Unit => μ)).measure_preimage_emb
    (MeasurableEquiv.piUnique _).measurableEmbedding s

def functionUnit (k : Jordan μ) : Jordan (Measure.pi (fun _ : Unit => μ)) where
  carrier := Homeomorph.funUnique Unit X ⁻¹' k
  property := {
    measurableSet := k.measurableSet.preimage (measurable_pi_apply ())
    null := by rw [← Homeomorph.preimage_frontier,eq,k.isJordan.null]
    compact := by rw [← Homeomorph.preimage_closure,
      Homeomorph.isCompact_preimage]; exact k.isJordan.compact
  }

lemma mem_functionUnit (k : Jordan μ) (g) : g ∈ k.functionUnit ↔ g () ∈ k := .rfl

lemma mass_functionUnit (k : Jordan μ) :
    (Measure.pi (fun _ : Unit => μ)).real k.functionUnit = μ.real k :=
  congrArg _ (eq _)

end Jordan


namespace LatticeModifications.FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p) {Ω : Set (Offset S.n F)}

abbrev Imprint (Ω : Set (Offset S.n F)) :=
  (l.geometry.pi Unit).Track ((fun x => x ()) ⁻¹' Ω)

abbrev imprint (h : Ω.Nonempty) : Wall.Setting (l.roster Unit) :=
  letI := (l.setting Unit).action
  { D := l.Imprint Ω
    action := inferInstanceAs (MulAction (Unit → l.J)ᵐᵒᵖ (l.Imprint Ω))
    plaques := (l.geometry.pi Unit).tracks (by
      obtain ⟨g,hg⟩ := h
      exact ⟨fun _ => g,hg⟩) }

abbrev fare (k : Jordan (Offset.Haar S.n F S.b)) : Set (l.Imprint Ω) → ℝ :=
  (l.geometry.pi Unit).fare k.functionUnit

end LatticeModifications.FieldSetup.Scope
end OAI.NumberTheory.Langlands
