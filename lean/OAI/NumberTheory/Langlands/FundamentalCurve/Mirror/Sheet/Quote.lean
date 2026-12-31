module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeCol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue

/-! Pricing passive sector cuts in columns. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open scoped Ac
set_option autoImplicit false
open Var Spindle

namespace Sheet

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Measured N] [Measured C] [TensorMeasured C] {S : Stage M N C}
variable {X : C} {s : Sheet S X}

structure Quote (s : Sheet S X) (p : s.ι → ℝ) (c : Col) (K : Sb (c.eval X)) : Prop where
  reg : (s.col c).reg K
  rank : rk K = ∑ i, p i * rk (s.sector i)
  price : (s.col c).g K = ∑ i, (p i * rk (s.sector i)) • s.mean i

namespace Valid

variable (hs : s.Valid)

def press := Hull.semble s.stripe hs.exit

set_option backward.isDefEq.respectTransparency.types false in
lemma quote (L : S.Laws) {p : s.ι → ℝ} {c : Col} (u)
    (h : ∀ i, rk (u i) = p i * len N (s.r.p i)) :
    s.Quote p c (hs.press c u) := by
  have hm (i) : rk ((hs.col c).band i (u i)) = p i * rk (s.sector i) := by
    erw [(hs.col c).rk_band L,hs.rk_sector L,h,mul_left_comm]
    rfl
  rw [press,hs.semble]
  exact ⟨(hs.col c).reg_striped L u,
    by simp only [(hs.col c).rk_striped,hm]; rfl,
    by simp only [(hs.col c).g_striped L,hm]; rfl⟩


include hs

omit [Abel N] [Measured N] in
lemma Quote.flat_rank {r : ℝ} {c : Col} {K} (h : s.Quote (fun _ => r) c K) :
    rk K = r * len C X := by rw [h.rank,← Finset.mul_sum, hs.sum_sector]

set_option backward.isDefEq.respectTransparency.types false in
lemma Quote.flat_price (L : S.Laws) {r : ℝ} {c : Col} {K} (h : s.Quote (fun _ => r) c K) :
    (s.col c).g K = r • s.g ⊤ := by simp [h.price,hs.formula L,Finset.smul_sum,smul_smul]

end Valid

end Sheet

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
