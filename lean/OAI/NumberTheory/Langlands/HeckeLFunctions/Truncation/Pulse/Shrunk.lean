module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Truncate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Prefix of the loss-domain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}

variable (P : Pulse p)

abbrev src (i) (j : Sb (P.dom i).obj) :
    Mor j.obj (P.X i).obj := j.incl ≫ₐ (P.dom i).incl

structure Shrunk (j : ∀ i, Sb (P.dom i).obj) : Prop where
  bundle (i) : IsBundle (j i).quot
  ui : UI U (fun i => Bundle.of (j i).obj)
  rank : Tendsto (fun i => (R i).rk (P.X i).obj - (R i).rk (j i).obj) U.f (𝓝 0)

abbrev subloss (i) (j : Sb (P.dom i).obj) :=
  ((P.dom i).incl.push j).quot

abbrev proj (i) (j : Sb (P.dom i).obj) :=
  ((P.dom i).incl.push j).proj

theorem short (i) (j : Sb (P.dom i).obj) :
    ShortExactA (P.src i j) (P.proj i j) := by
  refine ⟨j.incl_monic.seq (P.dom i).incl_monic, ExactA.iff_range.mpr ?_,
    Sb.proj_epic _⟩
  rw [src, proj, Sb.ker_proj, Mor.range_seq, j.range_incl]

namespace Bounded
variable {P} (h : P.Bounded)
include h

theorem rat (i) : (P.X i).Rat (P.Y i) (P.f i) := by
  obtain ⟨c,hc⟩ := h.away
  exact Bundle.d_ne_bot.mp (ne_of_gt ((show (⊥ : EReal) < c by simp).trans_le (hc i)))

theorem torsion (i) : IsTorsion (P.loss i) :=
  (Bundle.fiber_eq_top ..).mp (h.rat i).fiber_domain

theorem roof (i) (j : Sb (P.dom i).obj) :
    ∃ w, (P.X i).Roof (P.Y i) (P.f i) (P.src i j) w := by
  apply (h.rat i).range_le_domain_iff.mp
  exact (Mor.range_seq_le _ _).trans (P.dom i).range_incl.le

theorem exists_shrunk [U.CI] [∀ i, (R i).Coherent] : ∃ j, P.Shrunk j := by
  let A (i) := piece (P.X i) (P.dom i)
  have hr (i) : (R i).rk (A i).obj = (R i).rk (P.X i).obj :=
    (Bundle.fiber_top_iff_rk ..).mp (h.rat i).fiber_domain
  have tr := truncate_seq U A
    (by
      obtain ⟨c,hc⟩ := P.x.ui.rank
      refine ⟨c,hc.mono fun i hi => ?_⟩
      rw [Bundle.rank_eq_rk, hr, ← Bundle.rank_eq_rk]; exact hi)
    (by
      obtain ⟨c,hc⟩ := h.away
      exact ⟨c, Eventually.of_forall fun i =>
        EReal.coe_le_coe_iff.mp ((hc i).trans_eq (h.rat i).d_graph)⟩)
    (by
      intro i
      refine ((A i).dPlus_monic (P.X i) (P.dom i).incl_monic 0).trans ?_
      exact ((P.X i).dPlus_le_dAbs 0).trans_eq
        ((P.X i).neutral_iff_dAbs.mp (h.neutral i)))
  obtain ⟨j,hb,hu,ht⟩ := tr
  exact ⟨j,hb,hu, by simpa only [hr] using ht⟩

end Bounded

end OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse
