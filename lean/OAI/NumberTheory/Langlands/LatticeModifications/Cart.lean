module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads

/-! # Travel wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
variable {I : Type} {N : Ac.{0}} [Abel N] [Measured N]

namespace Bench

structure Cart (B : I → Bench) (N : Ac.{0}) [Abel N] [Measured N] where
  take (i) : AF N (B i).N
  weight (i a) : (B i).rank (take i a) = len N a

variable (U : UFrame I) {B : I → Bench}

@[instance_reducible]
def Cart.send (k : Cart B N) : AF N (thread U B) where
  obj x := ⟨fun i => k.take i x, _,.of_forall fun i => (k.weight i x).le⟩
  map f := U.spoolMor _ _ _ fun i => (k.take i).map f
  map_aid _ := U.spool_ext _ fun i => (k.take i).map_aid _
  map_seq f g := U.spool_ext _ fun i => (k.take i).map_seq f g
  map_add f g := U.spool_ext _ fun i => (k.take i).map_add f g

end Bench

namespace PIT.Hedge

variable {M : Machine I} {H : Hedge M}
  {D : Type} [AddCommGroup D]

abbrev Open.cart (o : H.Open) (eff : D → Prop) (k : Bench.Cart M.bench N) :=
  (o.carriage eff).restrict (k.send H.st.U)

end PIT.Hedge
end OAI.NumberTheory.Langlands.LatticeModifications
