module

public import OAI.NumberTheory.Langlands.LatticeModifications.Box

/-!
# Contact speed

Paper 4. Same slot, chamber and tags, one arm.
Defines the contact condition on strings in raw coordinates. When
using right offsets, apply after alignment into these coordinates.

Depth units: those of the input filtration `I`. For `Tags.depth`,
natural-log depth.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
variable {n : ℕ} {E : Type} {P : Profile n E}

namespace Profile

/-- Positive native speeds, with each proper panel's predecessor
strictly faster. The value at vertex 0 may for example be taken
`p *` the last. -/
structure Fast (p : ℝ) (w : P.BoxIdx → ℝ) : Prop extends Native p w where
  faster (i : P.Leg) : w (.inl i.succ) < w (.inl i.castSucc)

lemma Fast.scale {p t : ℝ} {w : P.BoxIdx → ℝ} (f : Fast p w) (ht : 0 < t) :
    Fast p (fun i => w i * t) where
  pos i := mul_pos (f.pos i) ht
  leg i := mul_le_mul_of_nonneg_right (f.leg i) ht.le
  cut := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right f.cut ht.le
  faster i := mul_lt_mul_of_pos_right (f.faster i) ht

end Profile

namespace Tags.String

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {D : Tags P A R}

/-- In contact through `t`, at speeds `w`. -/
def Contact (I : ℝ → Ideal R) (w : P.BoxIdx → ℝ) (t : ℝ) (x y : D.String) : Prop :=
  Box I (fun i => w i * t) x y

variable {I : ℝ → Ideal R} {w : P.BoxIdx → ℝ} {t s p : ℝ} {x y z : D.String}

namespace Contact

@[refl, simp]
lemma refl (x : D.String) : Contact I w t x x := Box.refl ..

@[symm]
lemma symm (h : Contact I w t x y) : Contact I w t y x := Box.symm h

@[trans]
lemma trans (h : Contact I w t x y) (k : Contact I w t y z) :
    Contact I w t x z := Box.trans h k

lemma down (h : Contact I w t x y) (anti : Antitone I)
    (n : Profile.Native p w) (le : s ≤ t) :
    Contact I w s x y :=
  Box.mono h anti (fun i => mul_le_mul_of_nonneg_left le (n.pos i).le)

end Contact
end Tags.String
end OAI.NumberTheory.Langlands.LatticeModifications
