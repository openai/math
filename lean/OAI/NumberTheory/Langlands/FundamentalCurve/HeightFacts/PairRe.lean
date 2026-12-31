module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
public import OAI.NumberTheory.Langlands.ED.Pairing

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division] [Division.Laws] [PencilExtension.{0}]
  {R : Arith} {s : Scalar R} {d e : Type} [Fintype d] [Fintype e]

local notation "j" => GaussRat.toComplex

omit [Division.Laws] in
private theorem q_eq (hs : s.Valid) {A : Diagram d R.B} (ha : s.Horizontal A) (x) :
    q A x = (gram A (j ∘ x) (j ∘ x)).re := by
  rw [ha.gram_diag hs]
  rfl

public theorem pair_re (ht : s.Valid)
    {A : Diagram d R.B} {B : Diagram e R.B} {X}
    (ha : s.Horizontal A) (hb : s.Horizontal B) (hx : Product s A B X) (x y) :
    (s.pair A B (j ∘ x) (j ∘ y)).re =
      (q X (Sum.elim x y) - q A x - q B y) / 2 := by
  have hX : s.Horizontal X := hx.1
  have h : s.Product A B X := ⟨by rw [joint_univ]; exact hX.pencil, hx.2⟩
  have he : j ∘ Sum.elim x y = leftRow (j ∘ x) + rightRow (j ∘ y) := by
    funext i
    cases i <;> simp [leftRow, rightRow]
  rw [q_eq ht hX, he, q_eq ht ha, q_eq ht hb,
    hX.gram_add_left ht, hX.gram_add_right ht, hX.gram_add_right ht,
    ha.gram_left ht hb h, ha.gram_right ht hb h,
    ← hX.conj_gram ht (leftRow _), ← ha.pair_eq ht hb h]
  simp only [Complex.add_re, Complex.conj_re]
  ring

public theorem product_exists (ht : s.Valid)
    {A : Diagram d R.B} {B : Diagram e R.B}
    (ha : s.Horizontal A) (hb : s.Horizontal B) :
    ∃ X, Product s A B X :=
  ⟨_, ha.cross ht hb, (ha.product_cross ht hb).splits⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
