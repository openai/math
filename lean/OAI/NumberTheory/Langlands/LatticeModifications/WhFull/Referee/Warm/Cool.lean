module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Selectors meet the loose-width criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

open scoped Ac

open PIT FullTest Supply Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}

open Bursary

variable {s : Station I} {y : Qty} {b : Bool} {m : I → Marker} {a : Batch M.N} {A : I → Tokens}

lemma Warm.gentle (h : Warm s b y m a) (k : Picks s.U a.words A) :
    Gentle s y m A := by
  have sub : ∀ᶠ i in s.U.f, A i ⊆ a.use i := k.mono fun i ⟨j,e⟩ => by
    rw [← e]
    exact a.subset_use i j
  have data : ∀ᶠ i in s.U.f, s.F.supports (A i).width ∧
      0 ≤ (A i).width ∧ (s.K i).Marked (A i) (m i) := by
    filter_upwards [k,h.terms] with i hk hi
    obtain ⟨j,e⟩ := hk
    rw [← e]
    exact (hi j).2
  refine ⟨h.white,data.mono (fun _ i => i.1), data.mono (fun _ i => i.2.1),
    tendsto_pi_nhds.mpr ?_, h.allowed.mono sub, h.spare.mono sub,
    (data.mono (fun _ i => i.2.2)).and h.slots, h.gate⟩
  intro c
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [k,h.widths c ε hε] with i hk hi
  obtain ⟨j,e⟩ := hk
  rw [← e, Rat.dist_eq]
  exact hi j

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee
