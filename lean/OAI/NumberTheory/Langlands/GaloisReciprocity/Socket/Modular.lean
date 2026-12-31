module

public import OAI.NumberTheory.Langlands.RankedDegree
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Recognizing a degree up to a modular term
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Socket

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M] [MetricSpace M] [RankMetric M]

/-- If a nonpositive function (typically the negative of a fee)
is obtained from a degree by pulling back along a continuous anti-hom
and adding a continuous modular term, it's a degree (given boundary
conditions). -/
theorem exists_degree (d : L → EReal)
    (hb : d ⊥ = 0) (ht : d ⊤ ≠ ⊥) (hbnd : ∀ x, d x ≤ 0)
    (D : Degree M) (f : L → M) (r : L → ℝ)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊓ f y)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊔ f y)
    (hm : ∀ x y, r (x ⊔ y) + r (x ⊓ y) = r x + r y)
    (hf : letI := Ranked.metricSpace L; Continuous f)
    (hr : letI := Ranked.metricSpace L; Continuous r)
    (hd : ∀ x, d x = D (f x) + ↑(r x)) :
    ∃ E : Degree L, ∀ x, E x = d x := by
  let := Ranked.metricSpace L
  refine ⟨⟨d, hb, ht, ⟨0, hbnd⟩, ?_, ?_⟩, fun x ↦ rfl⟩
  · intro x y
    rw [hd, hd, hd, hd, hs, hi, add_add_add_comm,
      add_add_add_comm (D (f x ⊓ f y)), ← EReal.coe_add, ← EReal.coe_add, hm,
      add_comm (D (f x ⊓ f y))]
    exact add_le_add (D.supermod ..) le_rfl
  · rw [funext hd]
    exact (D.upperSemicontinuous.comp hf).add'
      (continuous_coe_real_ereal.comp hr).upperSemicontinuous
      (fun x ↦ EReal.continuousAt_add (.inl (D.ne_top _)) (.inr (EReal.coe_ne_top _)))

end Socket
end OAI.NumberTheory.Langlands.GaloisReciprocity
