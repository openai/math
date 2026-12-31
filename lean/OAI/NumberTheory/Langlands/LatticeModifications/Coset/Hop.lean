module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-!
# Length via elementary modifications
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coset

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]

/-- Connected by at most `m` steps with tag `z`. -/
inductive Hop (z : Rˣ) (X : Coset n E A R) : Coset n E A R → ℕ → Prop
| refl (m) : Hop z X X m
| tail {Y Z m} (h : Hop z X Y m) {s : Step n E} (e : s.Modifies z Y Z) : Hop z X Z (m+1)

namespace Hop

variable {z : Rˣ} {X Y Z : Coset n E A R} {a b : ℕ}

lemma mono (h : Hop z X Y a) (le : a ≤ b) : Hop z X Y b := by
  induction h generalizing b with
  | refl => constructor
  | tail _ e ih =>
    cases b with
    | zero => simp at le
    | succ b => exact (ih (Nat.le_of_succ_le_succ le)).tail e

lemma trans (h : Hop z X Y a) (k : Hop z Y Z b) : Hop z X Z (a+b) := by
  induction k with
  | refl => exact h.mono (by omega)
  | tail _ e ih => exact ih.tail e

lemma edge {s : Step n E} (e : s.Modifies z X Y) : Hop z X Y 1 :=
  .tail (.refl 0) e

lemma symm (h : Hop z X Y a) : Hop z Y X a := by
  induction h with
  | refl => constructor
  | tail _ e ih => rw [add_comm]; exact (edge e.rev).trans ih

lemma smul (h : Hop z X Y a) (g : Gauge n E R) : Hop z (g • X) (g • Y) a := by
  induction h with
  | refl => constructor
  | @tail Y Z m _ s e ih =>
    apply ih.tail (s := s)
    obtain ⟨x,rfl,rfl⟩ := e
    rw [smul_mk,smul_mk,← mul_assoc]
    exact ⟨_,rfl,rfl⟩

lemma home_inv {x : Gauge n E R}
    (h : Hop z (mk A 1) (mk A x) a) : Hop z (mk A 1) (mk A x⁻¹) a := by
  simpa only [smul_mk,inv_mul_cancel,mul_one] using h.symm.smul x⁻¹

end Hop
end OAI.NumberTheory.Langlands.LatticeModifications.Coset
