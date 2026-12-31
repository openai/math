module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Probe billing and velocity duality
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

/-- Bundle scalar polarization through any functional on tests. -/
def probeForm (ℓ : M.Sq ι →ₗ[ℝ] ℝ) : M.Probe ι →ₗ[ℝ] M.Probe ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ℓ (M.dyad y x))
    (by intros; rw [← map_add]; congr 1; ext i j : 1; simp [mul_add])
    (by intros; rw [← map_smul]; congr 1; ext i j : 1; simp)
    (by intros; rw [← map_add]; congr 1; ext i j : 1; simp [add_mul])
    (by intros; rw [← map_smul]; congr 1; ext i j : 1; simp)

lemma probeForm_apply (ℓ : M.Sq ι →ₗ[ℝ] ℝ) (x y) :
    M.probeForm ℓ x y = ℓ (M.dyad y x) := rfl

@[simp] lemma probeForm_self (ℓ : M.Sq ι →ₗ[ℝ] ℝ) (x) :
    M.probeForm ℓ x x = ℓ (M.square x) := rfl

variable [Fintype ι]

/-- Billed coefficient of a pair. -/
def bill (g : M.Sq ι) := M.probeForm (M.eval g)

/-- Rent for a velocity. -/
def fee (Y : M.Sq ι) := M.a • M.bill (M.inv Y)

variable (g Y : M.Sq ι) (x y : M.Probe ι)

lemma bill_apply : M.bill g x y = M.theta (M.mix g x y) :=
  M.eval_dyad g y x

lemma bill_adj : M.bill gᴴ x y = M.bill g y x := by
  rw [bill_apply, ← M.star_mix, M.theta_star, bill_apply]

lemma fee_apply : M.fee Y x y = M.a * M.bill (M.inv Y) x y := rfl

lemma bill_mul : M.bill g x (Y *ᵥ y) = M.bill (g*Y) x y := by
  rw [bill_apply, bill_apply]
  congr 1
  apply M.twin_injective
  simp [M.twin_mix, M.col_mulVec, Matrix.mul_assoc]

@[simp] lemma bill_self : M.bill g x x = M.eval g (M.square x) := rfl

/-- Optimal velocity. -/
def pace : M.Probe ι := M.a⁻¹ • (Y *ᵥ (g *ᵥ x))

variable {M g Y x y}

lemma bill_comm (h : g.IsHermitian) (x y) : M.bill g x y = M.bill g y x := by
  rw [← M.bill_adj, h.eq]

lemma PD.fee_le (h : M.PD Y) (hx : M.PSD (Y - M.square x)) :
    M.fee Y x x ≤ M.a := by
  rw [M.fee_apply, M.bill_self]
  exact mul_le_of_le_one_right M.a_pos.le (h.eval_square_le_one hx)

lemma PD.fee_pace (h : M.PD Y) (g x y) :
    M.fee Y y (M.pace g Y x) = M.bill g y x := by
  classical
  rw [pace, map_smul, M.fee_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ M.a_pos.ne', one_mul, M.bill_mul, h.inv_mul, M.bill_mul, Matrix.one_mul]

lemma PD.euler_pace (h : M.PD Y) (g x) :
    let v := M.pace g Y x
    M.bill g x v + M.bill g v x - M.fee Y v v -
      M.eval g Y * M.bill g x x = -M.cost g (M.square x) Y := by
  dsimp
  rw [h.fee_pace, add_sub_cancel_right, pace, map_smul, M.bill_mul, M.bill_mul,
    M.bill_self, M.cost_comm, cost, M.eval_apply (g*Y*g), smul_eq_mul, neg_sub]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
