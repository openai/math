module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge
public import OAI.NumberTheory.Langlands.LatticeModifications.BrokerLoft
import Mathlib.LinearAlgebra.Countable

/-!
# Preassigned badge widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point


lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Badge.bronze (b : Badge) : b.chip.Bronze := rfl

def Copious (x : Badge → Chip) : Prop :=
  ∃ G : AddSubgroup ℝ, (∀ q : ℚ, (q : ℝ) ∈ G) ∧ (∀ b, (x b).width ∈ G) ∧
    ∀ b : Badge, ∀ w ∈ G, 0 < w →
      ∃ d : Badge, d.col = b.col ∧ d.q = b.q ∧ d.exp = b.exp ∧
        (x d).width = w ∧ (x d).expo = d.exp ∧ (x d).Bronze

namespace Copious

/-- Reassign an unused lane. -/
lemma reassign (x : Badge → Chip) (lane : ℕ) :
    ∃ y : Badge → Chip, Copious y ∧ ∀ b, b.lane ≠ lane → y b = x b := by
  let v : ℚ ⊕ Badge → ℝ := Sum.elim (↑) (fun b => (x b).width)
  let M := Submodule.span ℚ (Set.range v)
  have mq (q : ℚ) : (q : ℝ) ∈ M := Submodule.subset_span ⟨.inl q,rfl⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat M
  let y (b : Badge) : Chip :=
    if b.lane = lane then
      if h : 0 < (f b.id).val then { b.chip with width := (f b.id).val, width_pos := h }
      else b.chip
    else x b
  refine ⟨y, ⟨M.toAddSubgroup, mq, ?_, ?_⟩, fun b n => ite_eq_right n⟩
  · intro b
    unfold y
    split
    · split
      · exact (f b.id).property
      · exact mq b.q
    change (x b).width ∈ M
    exact Submodule.subset_span ⟨.inr b,rfl⟩
  · intro b w wm wp
    obtain ⟨i, hi⟩ := hf ⟨w,wm⟩
    let d := { b with lane := lane, id := i }
    have fw : (f d.id).val = w := congrArg Subtype.val hi
    refine ⟨d,rfl,rfl,rfl,?_⟩
    dsimp only [y]
    rw [ite_eq_left (show d.lane = lane from rfl), dite_eq_left (fw.symm ▸ wp)]
    exact ⟨fw,rfl,rfl⟩

end Copious

end OAI.NumberTheory.Langlands.LatticeModifications.Point
