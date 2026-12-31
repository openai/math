module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Coil

/-!
# Coil balance estimates
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Voice

def ceilingFee (J : Shape) (H : ℝ) := Real.exp (Fintype.card J.pos * H)

namespace Coil
variable (c : V.Coil J δ n)

lemma bound (hH : 0 ≤ H) :
    (1 + H/n) ^ Fintype.card c.B.pos ≤ ceilingFee J H := by
  rw [c.card,add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (H/n)) _).trans ?_
  rw [← Real.exp_nat_mul,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ c.nr.ne',ceilingFee]

abbrev rim {ι : Type} (X : M.Sq ι) (F : M.Rect ι J.pos) (q : ℝ) :=
  M.attach X (c.beam F) (q • M.eye _)

abbrev Roomy (m : Machine D.P) (X : M.Sq m.A.pos) (F : M.Rect m.A.pos J.pos) (q : ℝ) :=
  D.Legal (m.plus c.B) (c.rim X F q)

lemma fits (hx : D.Legal m X) (F : M.Rect m.A.pos J.pos) :
    ∀ᶠ q in Filter.atTop, c.Roomy m X F q := hx.eventually_plus _

variable (s : V.Stamp q (1 + H/n))

def balance (X : M.Sq m.A.pos) (F : M.Rect m.A.pos J.pos) (T : Rule m E) :=
  s.fund X (c.beam F) T

variable [SurfaceTheorem]

lemma extend {i : m.Emb d} (hi : D.Free i)
    {Y F} (hy : c.Roomy d Y F q) (ht : D.Formula T) :
    c.balance s Y F (T.extend i) = c.balance s (Y.submatrix i.a i.a) (F.submatrix i.a id) T := by
  let j := i.more (Function.Embedding.refl c.B.pos)
  have h := hy.mass_extend (hi.more (Function.Embedding.refl c.B.pos))
    (Arc.scroll_formula (ht.extend (.plus m c.B))
      (s.bank (sndA ..)) (fun _ => .inr (0,1 + H/n)))
  rw [show (c.rim Y F q).submatrix j.a j.a =
    c.rim (Y.submatrix i.a i.a) (F.submatrix i.a id) q from
    M.attach_submatrix _ _ _ i.a id] at h
  exact h

lemma le_balance (hx : c.Roomy m X F q) (ht : D.Formula T) (hu : D.Formula U) (hH : 0 ≤ H) :
    c.balance s X F T ≤ c.balance s X F U + D.short T U X * ceilingFee J H :=
  (s.le_fund hx ht hu (by positivity)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (c.bound hH)
      (sub_nonneg.mpr (hx.plus_left.weigh_mono (ht.inf hu) ht inf_le_left))))

lemma acc [PriceTheorem] (v : V.Regulated) (hx : c.Roomy m X F q) (ht : D.Formula T)
    {r : ℝ} (hr : 0 ≤ r) (small : δ*r ≤ H) (big : H ≤ n) :
    Acc (ceilingFee J H) (δ*r) (Fintype.card J.pos) (D.mass T X - c.balance s X F T)
      (δ * V.taxes X F r r T) (δ * V.taxes X F (n/δ) (H/δ) T) := by
  have hn := c.nr
  have hp := c.hδ
  have s1 : δ/n*r ≤ H/n := by rw [div_mul_eq_mul_div]; gcongr
  have h := s.acc hx v c.k ht (show 0 ≤ δ/n*r from by positivity)
    (s1.trans ((div_le_one hn).mpr big)) (by simpa) (c.bound ((by positivity : 0 ≤ δ*r).trans small))
  rw [Acc,c.card,Nat.cast_mul, mul_assoc _ (n:ℝ),
    show (n:ℝ) * (δ/n*r) = δ*r by field_simp] at h
  erw [← c.invoice hx.plus_left ht, ← c.invoice hx.plus_left ht,
    show δ/n*(n/δ) = 1 by field_simp,
    show δ/n*(H/δ) = 1 + H/n - 1 by field_simp; ring]
  exact h

end Coil
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
