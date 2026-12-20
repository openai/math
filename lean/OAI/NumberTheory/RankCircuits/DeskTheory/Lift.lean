module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Estate
public import OAI.NumberTheory.RankCircuits.DeskTheory.Support

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

namespace Estate

variable (E : Estate k) [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T : Config S K α}

lemma promote (hx : x.Stock) (v : FinPlace K) :
    (hx.world (E.arena v)).Carries id ((k.desk hx.promote).world v) id :=
  (hx.watches _).flight hx.promote.toStock (E.watch hx.promote v)

lemma intermediate (hx : x.Stock) (hT : T.Good) (v : FinPlace K) :
    ((hx.attach hT).world (E.arena v)).Carries id ((k.desk (hx.upgrade hT)).world v) id :=
  E.promote (hx.attach hT) v

include E

lemma upgrade (hx : x.Ready) (hT : T.Good) :
    (k.desk hx).Carries id (k.desk (hx.upgrade hT)) id := fun v =>
  ((E.watch hx v).attach ((hx.attach hT).watches _)).trans (E.intermediate hx.toStock hT v)

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
