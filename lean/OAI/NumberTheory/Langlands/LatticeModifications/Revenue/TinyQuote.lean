module

public import OAI.NumberTheory.Langlands.Revenue
public import OAI.NumberTheory.Langlands.Mask.Tiny
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.Combinatorics.Langlands.GapSup

/-!
# Mask-local comparison from tiny quotes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Revenue

open Combinatorics.Langlands

open Filter
open scoped Ac Topology

variable {C : Ac} [Abel C] [Measured C] {V : C}
variable {M : Type*} [GeneralizedBooleanAlgebra M]
variable {K : M → Sb V} {μ : M → ℝ}

private lemma claim_gap {z y x : Sb V} {a ε : ℝ} (hz : z ≤ x) (hy : y ≤ x)
    (hx : (1-ε)*a ≤ len C x.quot) (h : len C y.quot ≤ a) :
    gap z y ≤ ε*a := by
  refine (gap_mono_left hz y).trans ?_
  rw [gap, inf_eq_right.mpr hy, Sb.rk_eq, Sb.rk_eq]
  rw [sub_mul, one_mul] at hx
  linarith [(len C).sb_add_quot x,(len C).sb_add_quot y]

private lemma gap_sum (h : Resolves K) (z : Sb V) (s : Finset M) :
    gap z (K (s.sup id)) ≤ ∑ i ∈ s, gap z (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, h.bot, Finset.sum_empty, gap_nonpos, le_top]
  | insert i s hi ih =>
    rw [Finset.sup_insert, id_eq, h.sup, Finset.sum_insert hi]
    exact (gap_inf₂_right ..).trans (add_le_add le_rfl ih)

/-- To recognize a lower bound, it suffices to provide, locally on
tiny masks, a containing quote attaining nearly its allowed budget. -/
theorem le_of_tiny_quote (h : Revenue K μ) {Ω : M} {z : Sb V}
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Mask.tiny, i ≤ Ω →
      ∃ x, z ≤ x ∧ K i ≤ x ∧ (1-ε)*μ i ≤ len C x.quot) :
    z ≤ K Ω := by
  have tend : Tendsto (fun ε : ℝ => ε * μ Ω) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using!
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (μ Ω)))
  refine gap_nonpos.mp (ge_of_tendsto tend (mem_of_superset self_mem_nhdsWithin ?_))
  intro ε hε
  obtain ⟨p,hp⟩ := ((Mask.eventually_bits Ω).mp (Mask.eventually_tiny.mp (k ε hε) Ω)).exists
  change gap z (K Ω) ≤ ε * μ Ω
  have r := gap_sum h.toResolves z p.parts
  rw [p.sup_parts] at r
  refine r.trans ?_
  rw [← h.mass.sum_parts p, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨_,hx,hy,he⟩ := hp i hi (p.le hi)
  exact claim_gap hx hy he (h.bound i)

end OAI.NumberTheory.Langlands.LatticeModifications.Revenue
