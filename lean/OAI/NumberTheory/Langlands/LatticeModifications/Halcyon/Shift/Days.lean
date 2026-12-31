module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift

/-!
# Bare day: width-entry iso and thrift transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Halcyon

open _root_.CategoryTheory DG Price

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Supply Emission

/-- At the same-day same-records width inclusion, assuming admission:

* Full as well as direct entry is an iso of enhancements;
* Transfer thrift (of any isomorphism-invariant function on objects) from narrower to wider tube.
-/
structure Shift : Prop where
  iso [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
    {d : Deck U} {m : T.Records} {F G : Face}
    (h : x.Age U p s d F m) (k : x.Age U p s d G m)
    (sub : F ⊆ G) (slots : F.slots = G.slots)
    {c : Seal.Mode} (up : c.up) (a : (x.stage U).Admits c F G m) :
    IsIso (x.next U c F m G m)
  thrift [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
    {d : Deck U} {m : T.Records} {F G : Face}
    (h : x.Age U p s d F m) (k : x.Age U p s d G m)
    (sub : F ⊆ G) (slots : F.slots = G.slots)
    {c : Seal.Mode} (up : c.up) (a : (x.stage U).Admits c F G m)
    {n : ℕ} {ψ : (x.venue U c G m).C.triCat → ℝ}
    (i : ∀ {X Y}, (X ≅ Y) → ψ X = ψ Y)
    (t : Pair.Thrift (x.venue U c F m).P n (ψ ∘ (x.next U c F m G m).obj)) :
    Pair.Thrift (x.venue U c G m).P n ψ

end OAI.NumberTheory.Langlands.LatticeModifications.Halcyon
