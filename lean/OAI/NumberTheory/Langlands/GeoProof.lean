module

public import OAI.NumberTheory.Langlands.SelmerGeometric
public import OAI.ArithmeticGeometry.Langlands.Mono
public import OAI.NumberTheory.Langlands.RingFacts

import OAI.NumberTheory.Langlands.RegularExact
import OAI.NumberTheory.Langlands.PeriodConstants
import OAI.NumberTheory.Langlands.FRep.PeriodLift
import OAI.NumberTheory.Langlands.ClosureHom.Open

/-!
# Period admissibility inputs for geometric extension criterion
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

variable [PeriodRings] [PeriodRingFacts]

namespace FRep

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    {i : G →* Gp p} {X : FRep E G}

lemma Z1.mkH1_mem_g_iff (c : X.Z1) (hi : IsOpen (Set.range i)) (hX : X.DRAdmissible i) :
    X.mkH1 c ∈ X.pCondition i .g ↔ c.extension.DRAdmissible i := by
  have h1 := (BdR.action i).one
  rw [pCondition_g, c.mem_trivialized_iff_lift _ h1]
  refine ⟨fun h => admissible_of_period_lift c.incl c.proj c.shortExact.exact
    (show X.Admissible (BdR.rep i) from hX) (1 : E) (fun z => ⟨z, mul_one (z : E)⟩) h, ?_⟩
  intro hc
  let z : (1 : FRep E G).periods (BdR.rep i) :=
    ⟨PT.tmul ℚ_[p] E (1 : E) 1, by
      rw [mem_periods]
      intro g
      rw [diag_tmul, h1]
      rfl⟩
  obtain ⟨w, hw⟩ :=
    Admissible.periodsMap_surjective hc (BdR.regular hi) c.proj c.shortExact.surjective z
  exact ⟨w, w.prop, congrArg Subtype.val hw⟩

end FRep

instance : BK.Geo where
  sub h i hi hY := FRep.Admissible.of_injective (hY.dRAdmissible h)
    (BdR.regular ((pClosure _ _ h).isOpen_range (finite_pClosure ..))) i hi
  ext_iff h hX c := c.mkH1_mem_g_iff
    ((pClosure _ _ h).isOpen_range (finite_pClosure ..)) (hX.dRAdmissible h)

end OAI.NumberTheory.Langlands
