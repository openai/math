module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Receipt

/-!
# Divisibility chain

Here dyadic means rational with power-of-two denominator, not necessarily
a power of two. For paying, all denominations used are furthermore in
a chain for divisibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Finset

/-- The denominations in a draft. -/
def Coin (h : Dials) (q : ℚ) : Prop :=
  q = h.enlarged ∨ q = h.z ∨ q = h.z / 4

variable {S : Scheme} {d : Draft} {A : Tokens} {t : Token}

/-- All chip widths and all grain bills belong to this system. -/
lemma Receipt.change (r : Receipt S d A) (k : t ∈ A) :
    (∀ x ∈ ink S d t, Coin (dials d) x.q) ∧
    ∀ g ∈ S.dust d {t}, Coin (dials d) (weight g / S.fan.val) := by
  have i := r.issue t k
  unfold ink
  unfold stamp at i
  split at i
  · obtain ⟨_, e, x, y, w⟩ := i
    simpa [e, y] using (show Coin _ _ from .inl w)
  · obtain ⟨_, e, y, w⟩ := i
    simpa [e, y] using (show Coin _ _ from .inr (.inl w))
  obtain ⟨_, D⟩ := i
  refine ⟨?_, fun g hg => .inr (.inl (D.size g hg).2.2)⟩
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact .inr (.inr (D.quarters x h))
  obtain ⟨g, hg, h⟩ := mem_biUnion.mp h
  exact .inr (.inl ((D.size g hg).2.1 x h))

namespace Coin

def MulOf (q s : ℚ) : Prop := ∃ n : ℕ, q = n * s

variable {q q' s : ℚ} {h : Dials}

private lemma same : MulOf q q := ⟨1, by simp⟩
private lemma full : MulOf h.enlarged h.z := ⟨_, rfl⟩
private lemma quarter : MulOf h.z (h.z / 4) := ⟨4, by push_cast; ring⟩

private lemma chain (a : MulOf q q') (b : MulOf q' s) : MulOf q s := by
  obtain ⟨n, rfl⟩ := a
  obtain ⟨m, rfl⟩ := b
  exact ⟨n * m, by rw [Nat.cast_mul, mul_assoc]⟩

private lemma bottom (c : Coin h q) : MulOf q (h.z / 4) := by
  rcases c with rfl | rfl | rfl
  · exact chain full quarter
  · exact quarter
  · exact same

lemma comparable (c : Coin h q) (e : Coin h q') :
    MulOf q q' ∨ MulOf q' q := by
  rcases c with rfl | rfl | rfl
  · left
    rcases e with rfl | rfl | rfl
    · exact same
    · exact full
    · exact chain full quarter
  · rcases e with rfl | rfl | rfl
    · exact .inr full
    · exact .inl same
    · exact .inl quarter
  · exact .inr e.bottom

lemma dyadic (c : Coin h q) : ∃ n k : ℕ, q = n / 2 ^ k := by
  obtain ⟨n, rfl⟩ := c.bottom
  refine ⟨n, h.v.val + 2, ?_⟩
  simp only [Nat.cast_pow, Nat.cast_ofNat, Dials.z, Dials.M, pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

end Coin
end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
