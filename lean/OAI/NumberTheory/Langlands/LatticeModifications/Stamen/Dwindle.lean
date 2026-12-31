module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Coupon
public import OAI.NumberTheory.Langlands.Revenue
import OAI.Combinatorics.Langlands.GapInf

/-! Kernel comparison to finite coupons via pre-sheaf kernels -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open Combinatorics.Langlands
open Filter
open scoped Ac

variable {A : Ac} [Abel A] [Measured A] {v : A}
    {C : Type} [GeneralizedBooleanAlgebra C]

theorem dwindles (Ω : C) {K k : C → Sb v}
    {o : C → ℝ → Sb v} {μ : C → ℝ}
    (h : Revenue K μ) (r : MaskBound k μ) (g : k ≤ K)
    (hull : ∀ c ≤ Ω, ∀ N, 0 ≤ N → k c ≤ o c N) :
    Dwindles Ω (K Ω) o := by
  intro ε he
  obtain ⟨π,p⟩ := h.attain Ω ε he
  refine ⟨π,(eventually_ge_atTop 0).mono fun N hN => ?_⟩
  calc
    _ ≤ ∑ c ∈ π.parts, gap (K Ω) (o c N) := gap_finset_inf_right ..
    _ ≤ ∑ c ∈ π.parts, (μ c - len A (K c).quot) := Finset.sum_le_sum fun c hc => by
      refine (gap_anti_right (hull c (π.le hc) N hN) _).trans ((gap_mono_left (h.anti (π.le hc)) _).trans ?_)
      rw [gap, inf_eq_right.mpr (g c), le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add,
        Sb.rk_eq, Length.sb_add_quot, ← (len A).sb_add_quot (k c), add_comm]
      exact add_le_add (r.bound c) le_rfl
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib,r.mass.sum_parts]
      exact sub_le_comm.mp p

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
