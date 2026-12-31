module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Valid.Stretch

/-!
# Scalars paid by annual shifts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Wall Lab

namespace Salary

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}

variable (a : Salary s v Q)

/-- Paying top by constant-depth shift. -/
lemma fee_scalar (g : a.price.Good) (r : ℚ≥0) :
    a.fee (r • Q.costs.scalar).val = fun _ => (r : ℝ) * a.price.depth := by
  have e : a.fee Q.costs.scalar.val = fun _ => a.price.depth := by
    change a.price.read (Q.costs.eCost Q.costs.scalar) = _
    rw [Costs.eCost_scalar, g.scalar]
  change a.fee (r • Q.costs.scalar.val) = _
  rw [map_nnrat_smul,e,← NNRat.cast_smul_eq_nnqsmul ℝ]
  rfl

variable {a}

namespace Valid

variable (h : a.Valid)
include h

lemma beam (r : ℚ≥0) {c : Sun M} {kill : Bool}
    (b : Shift a.q 0 c ((r : ℝ) * a.price.depth))
    (k : kill = true → a.q.W ≤ (r : ℝ) * a.price.depth) :
    a.recipe.Beam c (r • Q.costs.scalar).val ((r : ℝ) * a.price.depth) kill where
  fee := a.fee_scalar h.tiler.toGood r
  aperture := rfl
  raises := h.raises (fun _ _ => rfl) le_rfl (r • Q.costs.scalar).2
  shift _ := b
  kill := k

lemma sun [Kit] (r : ℚ≥0) {c : Sun M} {kill : Bool}
    (b : Shift a.q 0 c ((r : ℝ) * a.price.depth))
    (k : kill = true → a.q.W ≤ (r : ℝ) * a.price.depth) :
    c.Pays s Q.ledger.heading a.office (r • Q.costs.scalar).val kill :=
  Kit.beam h.mild h.ready h.recipe _ _ _ _ (h.beam r b k)

end Valid

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
