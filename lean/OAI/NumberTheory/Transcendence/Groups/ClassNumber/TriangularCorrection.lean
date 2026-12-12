module
public import OAI.NumberTheory.Transcendence.Groups.ClassNumber.OrbitCoordinates
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unitriangular correction of a grading

When the orbit tensor and transported splitting have no negative-weight
coordinates, the grading defect is strictly triangular. A unitriangular
change of basis eliminates this defect. Its entries are rational regular
functions on GL/G, homogeneous under left diagonal scaling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.ClassNumber.OrbitPresentation

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    (P : OrbitPresentation G) (h : n → ℤ)

def correctionEntry (a b : n) : GL n ℂ → ℂ :=
  if h b < h a then fun q =>
    ((h b : ℂ) - h a)⁻¹ * ∑ c, if _ : h b < h c then
      correctionEntry a c q * P.gradingDefect h q c b
    else 0
  else fun _ => if a = b then 1 else 0
termination_by (h a - h b).toNat
decreasing_by omega

lemma correctionEntry_invariant (a b) : IsHomogeneousInvariant G (coordinateWeight a - coordinateWeight b) (P.correctionEntry h a b) := by
  rw [correctionEntry]
  split_ifs with hab he
  · have eq : ((h b : ℂ) - h a)⁻¹ = (↑(((h b : ℚ) - h a)⁻¹) : ℂ) := by simp
    rw [eq]
    apply IsHomogeneousInvariant.cmul
    apply IsHomogeneousInvariant.sum
    intro c
    by_cases hbc : h b < h c
    · simp_rw [dite_eq_left hbc]
      have := (correctionEntry_invariant a c).mul (P.gradingDefect_invariant h c b)
      rwa [sub_add_sub_cancel] at this
    · simp_rw [dite_eq_right hbc]
      exact IsHomogeneousInvariant.zero
  · subst b
    simpa using IsHomogeneousInvariant.const (G := G) 1
  · exact IsHomogeneousInvariant.zero
termination_by (h a - h b).toNat
decreasing_by omega

lemma correctionEntry_eq_of_le (q) {a b} (hab : h a ≤ h b) :
    P.correctionEntry h a b q = if a = b then 1 else 0 := by
  rw [correctionEntry, ite_eq_right (not_lt.mpr hab)]

lemma correctionEntry_eq_zero_of_lt (q) {a b} (hab : h a < h b) :
    P.correctionEntry h a b q = 0 := by
  rw [correctionEntry_eq_of_le P h q hab.le, ite_eq_right (ne_of_apply_ne h hab.ne)]

lemma det (q) : (Matrix.of (fun a b => P.correctionEntry h a b q)).det = 1 := by
  let M := Matrix.of (fun a b => P.correctionEntry h a b q)
  have ht : M.BlockTriangular (-h) := fun a b hab => P.correctionEntry_eq_zero_of_lt h q (neg_lt_neg_iff.mp hab)
  rw [ht.det]

  refine Finset.prod_eq_one fun i _ => ?_
  have : M.toSquareBlock (-h) i = 1 := by
    ext a b
    change P.correctionEntry h a.val b.val q = _
    have he : h a.val = h b.val := neg_injective (a.prop.trans b.prop.symm)
    simp only [correctionEntry_eq_of_le P h q he.le, one_apply, Subtype.ext_iff]
  rw [this, det_one]

def correction (q : GL n ℂ) : GL n ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of (fun a b => P.correctionEntry h a b q))
    (by rw [det]; exact one_ne_zero)

lemma regular_correction : Regular (P.correction h) :=
  regular_GL_iff_val.mpr (regular_matrix_iff.mpr fun a b => (P.correctionEntry_invariant h a b).regular)

lemma correction_twist (σ : GalC) (q) : twist σ (P.correction h q) = P.correction h (twist σ q) :=
  Units.ext (Matrix.ext fun a b => (P.correctionEntry_invariant h a b).twist_eval σ q)

lemma correction_mul_stabilizer (q) (g : G) : P.correction h (q * g.val) = P.correction h q :=
  Units.ext (Matrix.ext fun a b => (P.correctionEntry_invariant h a b).right q g)

lemma correction_weightDiag (d) (z) (q) :
    P.correction h (weightDiag d z * q) =
      weightDiag d z * P.correction h q * (weightDiag d z)⁻¹ := by
  ext a b
  change _ = adjointRepresentation (weightDiag d z) (P.correction h q).val a b
  rw [adjointRepresentation_weightDiag]
  exact (P.correctionEntry_invariant h a b).scale d z q

lemma correctedOrbitVector_invariant (i) :
    IsHomogeneousInvariant G (weight P.e i) (fun q => P.orbitVector (P.correction h q * q) i) where
  regular := (P.orbitVector_invariant i).regular.comp ((P.regular_correction h).mul regular_id)
  twist_eval σ q := by rw [(P.orbitVector_invariant i).twist_eval, twist_mul, P.correction_twist]
  right q g := by rw [P.correction_mul_stabilizer, ← mul_assoc, (P.orbitVector_invariant i).right]
  scale d z q := by rw [P.correction_weightDiag, mul_assoc, inv_mul_cancel_left, mul_assoc, (P.orbitVector_invariant i).scale]

lemma correctionEntry_mul_weight_difference (q)
    (hA : ∀ c b, h c ≤ h b → P.gradingDefect h q c b = 0) (a b) :
    ((h b : ℂ) - h a) * P.correctionEntry h a b q =
      ∑ c, P.correctionEntry h a c q * P.gradingDefect h q c b := by
  rcases lt_or_ge (h b) (h a) with hab|hab
  · rw [correctionEntry, ite_eq_left hab,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr (by exact_mod_cast hab.ne))]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hbc
    · rfl
    · rw [hA _ _ (not_lt.mp hbc), mul_zero]
  · rw [Finset.sum_eq_zero, P.correctionEntry_eq_of_le h q hab]
    · split_ifs with he
      · simp [he]
      · rw [mul_zero]
    intro c _
    rcases le_or_gt (h c) (h b) with hcb|hcb
    · rw [hA _ _ hcb, mul_zero]
    · rw [P.correctionEntry_eq_zero_of_lt h q (hab.trans_lt hcb), zero_mul]

lemma correctedOrbitVector_eq_zero (q)
    (hv : ∀ i, weight P.e i h < 0 → P.orbitVector q i = 0)
    (hr : ∀ i a b, P.splittingWeight i a b h < 0 → P.transportedSplitting q (Pi.single i 1) a b = 0) :
    ∀ i, weight P.e i h ≠ 0 → P.orbitVector (P.correction h q * q) i = 0 := by
  apply P.orbitVector_eq_zero_of_nonzero_weight h
  rw [adjointRepresentation_apply, Units.mul_inv_eq_iff_eq_mul, Matrix.mul_sub]
  ext a b
  rw [Matrix.sub_apply, diagonalGenerator, diagonal_mul, mul_diagonal, sub_eq_iff_eq_add, add_comm,
    ← sub_eq_iff_eq_add, mul_comm _ (↑(h b) : ℂ), ← _root_.sub_mul]
  exact P.correctionEntry_mul_weight_difference h q (P.gradingDefect_eq_zero_of_le h q hv hr) a b

end OAI.NumberTheory.Transcendence.Groups.ClassNumber.OrbitPresentation
