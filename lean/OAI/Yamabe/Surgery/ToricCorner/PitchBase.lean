module

public import OAI.Yamabe.Surgery.ToricCorner.Labels
public import OAI.Yamabe.Surgery.ToricCorner.PitchScale

namespace OAI

public noncomputable section
namespace Yamabe.Surgery.ToricCorner

/-- Seam pitch at thick transverse momentum. Same for ordinary and special
rays. -/
@[expose] def PitchClass.base (p : PitchClass) (S R : ℝ) : ℝ :=
  match p with
  | .deep => 3 * thin R S
  | _ => thin R 1

lemma PitchClass.base_pos (p : PitchClass) (S R : ℝ) : 0 < p.base S R := by
  cases p <;> simp [PitchClass.base, thin_pos]

lemma PitchClass.base_eq_of_ne_deep {p : PitchClass} (hp : p ≠ .deep) (S R : ℝ) :
    p.base S R = thin R 1 := by
  cases p <;> first | rfl | contradiction

end Yamabe.Surgery.ToricCorner

end

end OAI
