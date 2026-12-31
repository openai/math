module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match

/-!
# Halo uniqueness
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

variable {R : Roster} {S : Shape R} {r : S.Rotor} {A : R.Alg}

/-- At a mild cut, the badge partner is unique. -/
public theorem Mild.halo_unique (h : r.Mild) {c c' : Badge r.dst A}
    {b : Badge S A} (hc : r.Halo c b) (hc' : r.Halo c' b) : c = c' := by
  have e := hc.matrix.trans hc'.matrix.symm
  refine Badge.ext e (funext fun i => ?_)
  rcases Nat.eq_zero_or_pos (S.profile i).word.length with zero|pos
  · rw [hc.idle i zero, hc'.idle i zero]
  let j : (S.profile i).Leg := ⟨0, pos⟩
  have m : c.posts i ((r.wheel i).e j) = c'.posts i ((r.wheel i).e j) := by
    rcases h ⟨i, .inl j⟩ with k|k
    · exact (hc.steady i j k).trans (hc'.steady i j k).symm
    · exact (hc.turn i j k).trans (hc'.turn i j k).symm
  rw [Badge.posts, Badge.posts, e] at m
  calc
    c.g i = _ := c.mark i
    _ = _ := by rw [e, mul_right_cancel m]
    _ = c'.g i := Eq.symm (c'.mark i)


end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
