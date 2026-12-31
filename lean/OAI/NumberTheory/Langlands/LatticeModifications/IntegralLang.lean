module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Lang on integral gauge groups -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (E : Type)

class IntegralLang : Prop where
  gauge {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] [IsAlgClosed K]
      (σ : Equiv.Perm E) (b : Gauge n E (WittVector p K)) :
    ∃ x, x = Gauge.shiftMap σ (WittVector.map (pfrob K p)) x * b

variable {p n E} [IntegralLang p n E]

lemma IntegralLang.solve {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] [IsAlgClosed K]
    (σ : Equiv.Perm E) {b : Gauge n E (Laurent p K)} (hb : b.Bounded 0) :
    ∃ x : Gauge n E (Laurent p K), x.Bounded 0 ∧ x = Gauge.F σ x * b := by
  obtain ⟨b,rfl⟩ := Gauge.bounded_zero_iff.mp hb
  obtain ⟨x,h⟩ := IntegralLang.gauge σ b
  exact ⟨_,Gauge.bounded_laurent x,by rw [← Gauge.laurent_shiftMap_pfrob,← map_mul,← h]⟩

end OAI.NumberTheory.Langlands.LatticeModifications
