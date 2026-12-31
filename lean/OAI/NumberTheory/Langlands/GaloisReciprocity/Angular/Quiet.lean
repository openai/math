module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Orth

/-!
# Y-noise properties

Absorption of small errors, also through an orthogonal change of coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

abbrev Disp (r : ℕ) := Fin r → ℤ

variable {r n : ℕ}

def real (u : Disp r) : Vec r := fun i => u i

def reduce (n : ℕ) (u : Disp r) : Z n r := fun i => u i

lemma real_add (u v : Disp r) : real (u+v) = real u + real v := by
  ext; simp [real]

lemma reduce_add (u v : Disp r) : reduce n (u+v) = reduce n u + reduce n v := by
  ext; simp [reduce]

namespace YKit

variable (K : YKit r)

/-- The channel starting from y displaced by u. -/
def report (u : Disp r) (y : K.Y n) : K.Noise → K.Y n :=
  K.read (K.shift (reduce n u) y)

/-- Quiet-noise properties. -/
structure Quiet (L : ℝ) : Prop where
  absorb :
    Usual (cost L (-12)) (fun t : K.Noise =>
      ∀ u, len (real u) ≤ cost L 10 → ∃ t', K.jitter t + u = K.jitter t')
  spin {U} (hu : Orthogonal U) {n : ℕ} [Huge L n] (u v : Disp r)
      (hc : len (real u) ≤ n * cost L (-40))
      (h : len (U (real u) - real v) ≤ cost L 10) :
    Usual (err L) (fun s : K.Y n × K.Noise =>
      ∃ t, K.rot U (K.report u s.1 s.2) = K.report v (K.rot U s.1) t)

end YKit

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
