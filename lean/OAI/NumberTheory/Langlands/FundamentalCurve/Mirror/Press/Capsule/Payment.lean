module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Relay
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Balance
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst.Budget

/-!
# Nonnegative payment at record cuts, from quote covers

Fix one axis. By hypothesis, each record has a β bound on capacity
extras through the cut. Suppose arbitrary strictly higher real
bounds t are chosen at each record. For all large d, take a strike
and use `relay` to construct post bursts satisfying the capacity
bids d·rk + t. The abstract budget, pre capacity on the root cut,
and length balance then give 0 ≤ ∑ t. Thus no β can be −∞, and
the sum rule also works with weak real upper bounds.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open CategoryTheory.Langlands

open scoped Ac
open Recording Filter

private lemma redeem {Z : Type} [Fintype Z] [Nonempty Z] (β : Z → EReal)
    (hb : ∀ z, β z < ⊤)
    (h : ∀ t : Z → ℝ, (∀ z, β z < t z) → 0 ≤ ∑ z, t z) :
    (∀ z, ⊥ < β z) ∧ ∀ t : Z → ℝ, (∀ z, β z ≤ t z) → 0 ≤ ∑ z, t z := by
  classical
  constructor
  · intro i
    choose a ha _ using fun z => EReal.exists_between_coe_real (hb z)
    refine lt_of_le_of_ne bot_le (fun e => ?_)
    have h' : (∑ z, a z) + 1 ≤ ∑ z, a z := by
      have ht (z) : β z < ((a z - if z = i then (∑ z, a z) + 1 else 0 : ℝ) : EReal) := by
        by_cases hi : z = i
        · subst z; rw [← e]; exact EReal.bot_lt_coe _
        · rw [ite_eq_right hi, sub_zero]; exact ha z
      have H := h _ ht
      rwa [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
        sub_nonneg] at H
    exact (lt_add_one _).not_ge h'
  · intro t ht
    have hn : 0 < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have H := h (fun z => t z + ε / Fintype.card Z)
      (fun z => (ht z).trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right _ (div_pos hε hn))))
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne'] at H

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
variable {J : Type} [Fintype J]
variable {σ : Type} [Fintype σ]
variable {u : Capsule τ N} {f : TFun N C} {X : σ → C} {p : σ → Equiv.Perm J}
  [Abel C] [Measured C] [LengthComplete C] [TensorMeasured C]
  [Abel N] [Measured N] [TensorExact N] [DecidableEq J]
  {sg : Signs τ N}

lemma payment (hu : u.Good sg) (hsg : Signs.Closed sg) (hf : f.toAF.Scales 1)
    (hv : (u.table f X p).Valid)
    {U : Sb (bipro X)} {j : J ⊕ J} {β : Both J → EReal}
    (hq : ∀ z, u.Quote f X p z U j (β z)) :
    (∀ z, ⊥ < β z) ∧ ∀ t : Both J → ℝ, (∀ z, β z ≤ t z) → 0 ≤ ∑ z, t z := by
  refine redeem β (fun z => (hq z).lt_top) fun t ht => ?_
  have hd := eventually_all.mpr fun z => relay hu hsg hf.exact (hq z) (ht z)
  obtain ⟨d, hd, hd', s, hs⟩ :=
    (hd.and ((eventually_ge_atTop 2).and (hu.strike j))).exists
  exact Burst.budget hv _ _ (Burst.le_cap_tensor (s.seed f) U)
    (balance X p hu hf hv hd' j) t (fun z => hd z s hs)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
