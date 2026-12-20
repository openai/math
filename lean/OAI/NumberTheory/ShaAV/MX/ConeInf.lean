module

public import OAI.NumberTheory.ShaAV.MX.Cone
public import OAI.NumberTheory.ShaAV.Inf.Standard

/-!
# Cone laws on infinitesimal points
-/

public section
noncomputable section

namespace SAV.MX.Cone

variable (X : AV) {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]

lemma dot_lift (b : X.ι → ℂ) (x : X) :
    dot X b (X.lift x : X.Inf R).coord = algebraMap ℂ R (b ⬝ᵥ X.coord x) := by
  simp [dot, dotProduct]

variable [X.Standard] (p q : X.Inf R)

lemma step_coord : step X p.coord = p.normer 2 • ((2 : ℕ) • p).coord :=
  funext (p.dup_eval)

lemma pair_coord (i j : X.ι) : pair X p.coord q.coord i j =
    p.para q * (p + q).coord i * (p - q).coord j :=
  p.addPoly_eval q i j

private lemma normer_one : p.normer 1 = 1 := by
  apply (p.unit_normer 1).mul_left_cancel
  simpa using (p.normer_mul 1 1).symm

lemma iter_coord (l : ℕ) :
    iter X l p.coord = p.normer (2 ^ l) • ((2 ^ l : ℕ) • p).coord := by
  induction l with
  | zero => rw [iter_zero, pow_zero, pow_zero, one_smul, normer_one, one_smul]
  | succ l ih =>
    rw [iter_succ, ih, step_smul, step_coord, smul_smul,
      pow_succ' _ l, p.normer_mul, pow_succ' _ l, mul_smul _ _ p, mul_comm]
    rw [show (2 ^ l : ℤ) • p = (2 ^ l : ℕ) • p from by
      simpa using natCast_zsmul p (2 ^ l)]
    rfl

end SAV.MX.Cone
