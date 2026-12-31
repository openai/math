module

public import OAI.NumberTheory.Langlands.Price.Factor
public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
public import OAI.NumberTheory.Langlands.DG.Mist

/-! # Wavering price actions on a venue -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open DG

variable {ι : Type} {L : Lab ι} {A : Ac.{0}} [Tensor A]
  (V : L.Venue) (w : A → ℝ)

/-- Uniformity via mist. Entails orbit isomorphy including
on countable diagrams (cf. `Mist.same_diag`). -/
structure Revel (e : Performance V.C A) : Prop where
  factor (a) {z} (hz : z ∈ L.tube) :
    (V.P.price z).Factor (V.P.price z) (fun x => e.action x a) (w a)
  wave : ∃ q : Mist, ∀ {a b}, w a = w b → q.Like (e.actor a) (e.actor b)

namespace Revel

variable {V w} {e : Performance V.C A}

lemma uniform (h : V.Revel w e) (x) {a b} (k : w a = w b) :
    Nonempty (IsoA (e.action x a) (e.action x b)) := by
  obtain ⟨q,p⟩ := h.wave
  exact (q.same (p k) x).map acIso

lemma regular [Abel A] [Measured A] (h : V.Revel (len A) e) :
    Calibration.Regular e.action := by
  obtain ⟨q,p⟩ := h.wave
  exact q.regular e (fun _ _ => p)

end Revel
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

