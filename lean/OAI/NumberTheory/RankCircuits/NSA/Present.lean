module
public import OAI.NumberTheory.RankCircuits.NSA.Legal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

section
variable {I : Obj} {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop)

/-- Showing a family legal by presenting a legal witness. -/
theorem legal_family_present (b : ∀ i, β i) (a : ∀ i, α i)
    (ha : Legal a) (h : ∀ i, R i (a i) (b i)) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  exact legal_fun fun _ r hr =>
    (plot_present (fun j => R (r j)) _).mpr ⟨_, ha.map hr, fun j => h _⟩

/-- Characterizing legal families over a testable probe. -/
theorem legal_family_present_iff [Testable I] (b : ∀ i, β i) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b ↔ ∃ a : ∀ i, α i, Legal a ∧ ∀ i, R i (a i) (b i) := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  refine ⟨?_, fun ⟨_,ha,h⟩ => legal_family_present R _ _ ha h⟩
  intro hb
  obtain ⟨J,r,s,e⟩ := Testable.exists_retract (A := I)
  obtain ⟨a,ha,h⟩ := (plot_present (fun j => R (r j)) _).mp (hb.map (plot_arr r))
  let P (k : I → I) := ∃ f : ∀ i, α (k i), Legal f ∧ ∀ i, R (k i) (f i) (b (k i))
  have p : P (fun i => r (s i)) :=
    ⟨fun i => a (s i), by legal, fun i => h _⟩
  rw [funext e] at p
  exact p

end
end OAI.NumberTheory.RankCircuits.NSA
