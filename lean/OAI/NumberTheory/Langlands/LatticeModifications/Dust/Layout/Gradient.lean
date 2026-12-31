module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Cell.Repeat

/-! Combined lo-array error controlled by the label bill. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout
open Supply

variable {K : Ac.{0}} [Tensor K]
variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF K C}
variable {p : Porthole F} {m : Mill K Badge} (s t : Layout m p)

def error (c : Cell Badge) : ℝ :=
  dist (s.col c) (t.col c) + dist (s.row c) (t.row c)

lemma error_nonneg (c) : 0 ≤ s.error t c := add_nonneg dist_nonneg dist_nonneg

/-- Raw, unnormalized. -/
lemma error_le (c : Cell Badge) (r : p.rank (m.car c.G) = 1)
    (a : Badges → ℝ) {w : ℝ} (nw : 0 ≤ w)
    (b : ∀ Y, Label c Y → dist (s.base Y) (t.base Y) * w = a Y) :
    s.error t c * w ≤ c.bill a := by
  classical
  let := Fintype.ofFinite (Pair c.G)
  refine (mul_le_mul_of_nonneg_right (add_le_add
    ((s.col_diag c).dist_le (t.col_diag c))
    ((s.row_diag c).dist_le (t.row_diag c))) nw).trans ?_
  simp only [p.dist_cyl,r,mul_one,Cell.bill,finsum_eq_sum_of_fintype,add_mul,Finset.sum_mul]
  exact le_of_eq (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ => b _ (.base _))
    (Finset.sum_congr rfl fun i _ => b _ (.row _ _ i.mates.mem)))

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout
