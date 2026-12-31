module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-!
# Hedge twirl

Graph map moving shooters in active supports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG

variable {I : Type} {M : Machine I} {G H : Hedge M}
variable (ν : ∀ i, (M.bench i).S.Move)

def Shoot.twirl {a b} (f : Shoot M a b) : Shoot M a b :=
  fun i => .mk ((M.bench i).s.move (ν i) (f.val i).arr)

namespace Hedge

structure Twirls (G H : Hedge M) (ν : ∀ i, (M.bench i).S.Move) : Prop where
  grown : ∀ {a}, G.Grown a → H.Grown a
  legal : ∀ {a b} {f : Shoot M a b}, G.Legal f → H.Legal (f.twirl ν)

variable {ν}

def Twirls.graph (h : G.Twirls H ν) : G.grove.graph.Map H.grove.graph where
  obj x := ⟨x.val, h.grown x.property⟩
  map e := ⟨e.shoot.twirl ν, h.legal e.legal⟩

def Twirls.seeds (h : G.Twirls H ν) {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (G.grove.seeds eff).Map (H.grove.seeds eff) :=
  h.graph.box (.id _)

end Hedge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
