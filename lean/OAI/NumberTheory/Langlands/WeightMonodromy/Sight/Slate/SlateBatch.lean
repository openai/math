module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Slate

/-!
# Shifted requests form a fixed finite batch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Filter ArithmeticGeometry.Langlands.Adic

namespace Slate

variable {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*}
  {G : Type} [Mul G]
  (q : Slate G Key) (ρ : Gp p → G) (s : Shot q.q)

def Batch (P : Marker G → Prop) : Prop :=
  ∀ m ∈ q.ms, P (q.tgt ρ m) ∧ ∀ i, P (q.src ρ s m i)

theorem batch {ι : Type*} {l : Filter ι} {P : ι → Marker G → Prop}
    (h : ∀ m, ∀ᶠ i in l, P i m) :
    ∀ᶠ i in l, q.Batch ρ s (P i) := by
  unfold Batch
  rw [eventually_all_finset]
  intro m _
  exact (h _).and (eventually_all.mpr fun _ => h _)

end Slate
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
