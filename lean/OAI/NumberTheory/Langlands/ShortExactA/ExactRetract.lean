module

public import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Retract of short exact sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z X' Y' Z' : C}

theorem ShortExactA.of_retract {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (h : ShortExactA f g)
    {i : Mor X' X} {j : Mor Y' Y} {k : Mor Z' Z}
    {p : Mor X X'} {q : Mor Y Y'} {r : Mor Z Z'}
    (hi : i ≫ₐ p = aid _) (hj : j ≫ₐ q = aid _) (hk : k ≫ₐ r = aid _)
    (a : f' ≫ₐ j = i ≫ₐ f) (b : g' ≫ₐ k = j ≫ₐ g)
    (c : f ≫ₐ q = p ≫ₐ f') (d : g ≫ₐ r = q ≫ₐ g') :
    ShortExactA f' g' := by
  have ii : Function.LeftInverse p i := fun x => by rw [← Mor.seq_apply, hi]; simp
  have kk : Function.LeftInverse r k := fun x => by rw [← Mor.seq_apply, hk]; simp
  have a' x : j (f' x) = f (i x) := by rw [← Mor.seq_apply, a, Mor.seq_apply]
  have b' y : k (g' y) = g (j y) := by rw [← Mor.seq_apply, b, Mor.seq_apply]
  constructor
  · intro x y e
    exact ii.injective (h.monic (by rw [← a', ← a', e]))
  · intro y
    constructor
    · intro e
      obtain ⟨x,hx⟩ := (h.exact (j y)).mp (by rw [← b', e]; simp)
      exact ⟨p x, by rw [← Mor.seq_apply, ← c, Mor.seq_apply, hx,
        ← Mor.seq_apply, hj]; simp⟩
    · rintro ⟨x,rfl⟩
      apply kk.injective
      rw [b', a', (h.exact _).mpr ⟨_, rfl⟩]
      simp
  · intro z
    obtain ⟨y,hy⟩ := h.epic (k z)
    exact ⟨q y, by rw [← Mor.seq_apply, ← d, Mor.seq_apply, hy, kk z]⟩

end OAI.NumberTheory.Langlands
