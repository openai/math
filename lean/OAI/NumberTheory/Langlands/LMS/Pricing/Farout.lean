module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Issue
import OAI.NumberTheory.Langlands.LMS.GradingRules
import OAI.NumberTheory.Langlands.LMS.ShearLe
import OAI.NumberTheory.Langlands.LMS.Tangency
import OAI.NumberTheory.Langlands.UncrossingConcavity
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BT.CAT

/-! # Connecting the pricing geometry -/

namespace OAI.NumberTheory.Langlands.LMS.Pricing

variable (C : Ac) [Tensor C] [Rows C]

public theorem curve (G : LMS C) : Height.CurveLaw G := by
  intro A f c _ hu hs hm
  let := BTMetric.rankCC (G A)
  exact hm.eGeoConcave hu hs

theorem gr_link (G : LMS C) [G.Cone] {A B : Row C} (h : A.Same B) (x : G h.sum) :
    Link h x (G.gr h x) where
  split := ⟨_, _, rfl⟩
  pair := G.pairing_probe_gr h x
  limit := G.tangency h x

public theorem tilt : Tilt C := by
  intro A
  refine ⟨.trans (.shear .rfl (aid _)) (.sumComm .rfl), ?_, ?_⟩
  · intro L z
    rw [L.act_trans, (L.shear_sum_eq_iff ..).mpr le_rfl, L.act_sumComm]
  · intro G _ a b
    rw [G.act_trans]
    have hx := gr_link C G .rfl
      (G.act (.sumComm .rfl) (G.act (.shear .rfl (aid _)) (G.sum .rfl a b)))
    rwa [gr, G.proj_swap_shear_sum, G.rest_swap_shear_sum] at hx

end OAI.NumberTheory.Langlands.LMS.Pricing
