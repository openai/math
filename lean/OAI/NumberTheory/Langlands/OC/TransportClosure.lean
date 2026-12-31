module

public import OAI.NumberTheory.Langlands.OCTransport
import OAI.NumberTheory.Langlands.OC.Prism.PrismStrong
import OAI.NumberTheory.Langlands.OC.Prism.PrismScale
import OAI.NumberTheory.Langlands.OC.Composite.CompositeRelay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistClosure

/-!
# Transport: closure
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


theorem transport : Transport := by
  let := Arith.pairTwistAPI
  exact {
    rescale {s} _ _ d hI c :=
      ⟨Prism.realization (s := s) (t := s.rescale c)
        ⟨c.property, id, tendsto_id, s.rescale_ratio c⟩
        (Prism.rescale c hI) (Prism.rescale_matches c hI) d⟩
    strong d m hm h :=
      ⟨Prism.realization (.same id tendsto_id (.of_forall fun _ => rfl))
        (Prism.strong m hm) (Prism.strong_matches hm h) d⟩
    relay p _ d := ⟨Composite.realization p d⟩
    restrict d _ e hU hD :=
      ⟨Prism.realization (.same e hU hD) _ (Prism.same_matches _) d⟩
  }

end OAI.NumberTheory.Langlands.OC
