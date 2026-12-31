module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Real second gap including interference term
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

section
variable {ι : Type}

def duo (x y : M.Probe ι) :=
  (2⁻¹ : ℝ) • (M.square (x+y) - M.square x - M.square y)

lemma duo_eq (x y : M.Probe ι) :
    duo x y = (2⁻¹ : ℝ) • (M.dyad x y + M.dyad y x) := by
  rw [duo, M.square_add]
  congr 1; abel

variable [Fintype ι] {G : M.Sq ι}

lemma eval_duo (h : G.IsHermitian) (x y) : M.eval G (duo x y) = M.theta (M.mix G x y) := by
  rw [duo_eq, map_smul, map_add, M.eval_dyad, M.eval_dyad,
    ← M.theta_star, M.star_mix, h.eq, smul_eq_mul]
  ring

def charge (G : M.Sq ι) (x y : M.Probe ι) : ℝ :=
  M.eval G (M.square x) * M.eval G (M.square y) - M.a⁻¹ * (M.eval G (duo x y))^2

lemma cost_le (h : G.IsHermitian) (x y) :
    M.cost G (M.square x) (M.square y) ≤ charge G x y := by
  rw [M.cost_square h, charge, eval_duo h]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (M.theta_sq_le_normSq _) (inv_nonneg.mpr M.a_pos.le)) _

def Pastel (x : M.Mat) := ∃ r : ℝ, x = r • (1 : M.Mat)

lemma pastel_zero (M : ModeAlg) : Pastel (0 : M.Mat) := ⟨0, (zero_smul _ _).symm⟩

lemma Pastel.add {x y : M.Mat} : Pastel x → Pastel y → Pastel (x+y) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, (add_smul ..).symm⟩

lemma cost_eq (h : G.IsHermitian) {x y} (hp : Pastel (M.mix G x y)) :
    M.cost G (M.square x) (M.square y) = charge G x y := by
  rcases hp with ⟨r,hr⟩
  rw [M.cost_square h, charge, eval_duo h, hr]
  simp [ModeAlg.normSq, sq]

end

lemma pastel_sector (M : ModeAlg) {w : Ctx Noise} (m : Matching w) (i j) :
    Pastel (m.mean M i j) := by
  induction m with
  | unit => cases i
  | pair x y =>
      change Pastel (Matching.pairMean M x y i j)
      cases i <;> cases j <;>
        simp [Matching.pairMean, Pastel, smul_smul] <;> exact ⟨_,rfl⟩
  | join l r il ir =>
      cases i <;> cases j
      · exact il _ _
      · exact pastel_zero M
      · exact pastel_zero M
      · exact ir _ _
  | reindex m e ih => exact ih (e.equiv.symm i) _

lemma herm_sector (M : ModeAlg) {w : Ctx Noise} (m : Matching w) : (m.mean M).IsHermitian := by
  induction m with
  | unit => exact Matrix.isHermitian_zero
  | pair x y =>
      change (Matching.pairMean M x y).IsHermitian
      simp [Matching.pairMean, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
  | join l r il ir =>
      change (Matrix.fromBlocks (l.mean M) 0 0 (r.mean M)).IsHermitian
      simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, il.eq, ir.eq]
  | reindex m e ih => exact ih.submatrix _

variable {X : C}

/-- No non-scalar interference for the sector pool. -/
def Pure (s : Sheet S X) (x y : M.Probe s.slot) : Prop :=
  ∀ i, Pastel (M.mix (s.mean i) x y)

namespace Sleeve
variable [Measured C] (l : Sleeve S X)

def echo (x y : M.Probe l.s.slot) :=
  l.gap (M.square x) (M.square y) - M.a⁻¹ * l.gap (duo x y) (duo x y)

lemma echo_charge (x y) :
    l.echo x y = ∑ i, l.plate i * charge (l.s.mean i) x y -
      ∑ i, l.prob i * charge (l.slope i) x y := by
  simp only [echo, gap, charge, sq, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm _ M.a⁻¹, ← Finset.mul_sum]
  ring

def due (x y : M.Probe l.s.slot) :=
  l.s.euler (M.square x) (M.square y) -
    ∑ i, l.F.mass i * charge (l.slope i) x y

variable {l}

lemma due_eq (h : l.s.Valid) (hp : 0 < len C X) {x y} (hxy : Pure l.s x y) :
    l.due x y = len C X * l.echo x y := by
  rw [echo_charge, due, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← h.push_sector i, (len C).sb_push_monic h.monic, ← Sb.rk_eq,
      cost_eq (herm_sector ..) (hxy i), ← mul_assoc, plate]
    change _ * charge (l.s.mean i) _ _ = _
    rw [mul_div_cancel₀ _ hp.ne']
  · exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, prob, mul_div_cancel₀ _ hp.ne']

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
