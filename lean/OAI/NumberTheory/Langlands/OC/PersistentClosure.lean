module

public import OAI.NumberTheory.Langlands.OC.Persistent
import OAI.NumberTheory.Langlands.OC.Prism.PrismStrong
import OAI.NumberTheory.Langlands.OC.Composite.CompositeData
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistClosure

/-!
# Persistent: closure
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


theorem persistent : Persistent := by
  let := Arith.pairTwistAPI
  exact {
    ultra p s F cofinal good := by
      choose d hd using good
      exact ⟨_, Composite.full p (exhausts_below F cofinal hd)⟩
    reindex e hU hD _ hd :=
      ⟨_, (Prism.same _).carry_full (.same e hU hD) _ hd⟩
    push m hm _ hd :=
      ⟨_, (Prism.strong m hm).carry_full
        (.same id tendsto_id (.of_forall fun _ => rfl)) _ hd⟩
  }

end OAI.NumberTheory.Langlands.OC
