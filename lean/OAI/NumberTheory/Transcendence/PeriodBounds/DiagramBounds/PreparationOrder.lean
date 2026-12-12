module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Diagram
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.RecoverySyntax

/-! Ordering dishes, for specialization and preparation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open Seating

variable [Digit] {B : Type} [Finite B] (I : B → Type)
  [∀ b, Finite (I b)] (N : ℕ)

/-- One exact grammar shape (for both moving program and reference),
one label-width budget.
A dish can be ordered knowing just platter and its seating plan, at any k.
Raw syntax, independent in particular of any archimedean packet,
field, geometry choices, lattice level, or implementation of gates. -/
structure Invoice where
  recipe : Recipe
  budget : ℝ
  order (k : ℝ) {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y] [Alphabet Y]
    (m : SampleProduct I R Y) (p : Plan R N) : SeedPreparation (p.inputsOf I) Y

variable {I N}

structure Ready (k : ℝ) {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y]
    (m : SampleProduct I R Y) (p : Plan R N) : Prop where
  one : 1 ≤ k
  fits : m.src.Fits N k
  plan : p.Fits k
  reset : p.Reset m.src

def Invoice.Signed (v : Invoice I N) : Prop :=
  ∀ (k : ℝ) {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y] [Alphabet Y]
    (m : SampleProduct I R Y) (p : Plan R N), Ready k m p →
      (v.order k m p).recipe = v.recipe ∧
        width (Y × (v.order k m p).W) ≤ v.budget * Real.log k

variable {R : B → ℕ → Type}

omit [Finite B] in
lemma empty_fit (N : ℕ) (hR : ∀ b, Nonempty (R b 0)) :
    ∃ p : Plan R N, ∀ k, 1 ≤ k → p.Fits k := by
  refine ⟨⟨fun z => ?_⟩, ?_⟩
  · exact Sum.rec (motive := Entry R)
      (fun z => ULift.up (⟨.point 0, (hR z.1).some⟩ : Bin R z.1))
      (fun _ => trivialRow) z
  · intro k hk z
    change ((Region.point 0).len : ℝ) ≤ _
    simpa using mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hk)

/-- Plan available total in k; its slots fit given `1 ≤ k`.
Ready given that platter fits as well. -/
lemma available {Y : Type} [AddCommGroup Y]
    (hR : ∀ b, Nonempty (R b 0))
    (m : SampleProduct I R Y) (N : ℕ) (k : ℝ) :
    ∃ p : Plan R N, 1 ≤ k →
      p.Fits k ∧ (m.src.Fits N k → Ready k m p) := by
  by_cases h : 1 ≤ k ∧ m.src.Fits N k
  · obtain ⟨p, e, w, he⟩ := seat hR h.1 _ h.2.toSmall
    exact ⟨p, fun _ => ⟨w, fun _ => ⟨h.1, h.2, w, e, he⟩⟩⟩
  · obtain ⟨p,w⟩ := empty_fit N hR
    exact ⟨p, fun hk => ⟨w k hk, fun h' => (h ⟨hk,h'⟩).elim⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
