module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ReadWall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-! # Degree of an overlap tensor square -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wander

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A : R.Bundle} {p q : A.Cut}

def loss (A : R.Bundle) (p q : A.Cut) : R.C :=
  (A.sat p ⊔ A.sat q).quot

def cost (A : R.Bundle) (p q : A.Cut) : ℝ :=
  R.deg (loss A p q ⊗ₒ loss A p q)

lemma cost_eq {X} (r : OverlapRecord A p q X) :
    cost A p q = R.deg (X ⊗ₒ X) :=
  (R.deg_iso (r.iso.some.tensor r.iso.some)).symm

lemma cost_square (x : A.Rational p) (y : A.Rational q) :
    cost A p q = R.deg (loss (A.tensor A) (p.wall p) (q.wall q)) := by
  rw [cost, loss, loss, (isSat_wall x x).sat_eq, (isSat_wall y y).sat_eq, ← Sb.wall_sup₂]
  exact (R.deg_iso (Sb.wallQuot ..)).symm

private lemma charge (x : A.Rational p) (y : A.Rational q) (h : R.deg (A.sat q).quot = 0)
    (δ : ℝ) : δ ≤ R.deg (loss A p q) ↔
      ↑(δ + R.deg (A.sat p).obj) ≤ A.d (p ⊓ q) := by
  rw [(x.inf y).d_eq, EReal.coe_le_coe_iff, x.sat_inf y, loss]
  have := R.deg_exact (A.sat q).short
  have := R.deg_exact (A.sat p ⊔ A.sat q).short
  have := R.deg_sup_add_deg_inf (A.sat p) (A.sat q)
  constructor <;> intro <;> linarith

lemma cost_charge (n : A.Neutral) (x : A.Rational p) (y : A.Clear q) (δ : ℝ) :
    δ ≤ cost A p q ↔
      ↑(δ + R.deg ((A.tensor A).sat (p.wall p)).obj) ≤
        (A.tensor A).d (p.wall p ⊓ q.wall q) := by
  have r := y.asRat
  rw [cost_square x r]
  apply charge (isSat_wall x x).rational (isSat_wall r r).rational
  have h0 : R.deg (A.sat q).obj = 0 := by exact_mod_cast r.d_eq.symm.trans y
  have e := R.deg_exact (A.sat q).short
  rw [show R.deg A.obj = 0 from n.deg, h0, zero_add] at e
  have := r.isSat.2
  rw [(isSat_wall r r).sat_eq, R.deg_iso (Sb.wallQuot ..), R.deg_tensor, ← e]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Wander
