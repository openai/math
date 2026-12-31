module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Expansion
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw

/-! # Layout enlargement on literal seed graphs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {A B : x.Layouts}

/-- Using the same shots in the larger room. -/
abbrev stretch (w : x.Growth U A B) (F : Face) (m : S.Records) :
    (net (x.resize A) U F m).Map (net (x.resize B) U F m) where
  obj := (w.includes F m).graph.obj
  map e := ⟨e.shoot,e.legal.width,
    (e.legal.supports.and w.region).mono fun _ i => i.1.mono i.2,e.legal.accepts⟩

variable {G : Face} {h : Perch x U F G m}

/-- Extra Z space. -/
abbrev plus (h : Perch x U F G m) : Expansion h.ex U :=
  ⟨fun i => (h.C i).regionSeed,.of_forall fun _ => le_sup_left⟩

class SaddleLaw : Prop where
  stretch_linked {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {A B : x.Layouts} {p s} (w : x.Enlarges U A B p s F m) :
    Linked (x.enlarge U A B .direct F m) (stretch w.toGrowth F m)
  plus_enlarges {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records} {G : Face} {h : Perch x U F G m} {p s} :
    h.ValidAt p s → x.Enlarges U h.A h.C p s F m

lemma plus_linked [SaddleLaw] {p s} (v : h.ValidAt p s) :
    Linked (bridge h) (plus h).push :=
  SaddleLaw.stretch_linked (SaddleLaw.plus_enlarges v)

omit [Serre.Available] in
lemma fitting_enlarges {p s} {c : Config x}
    (v : h.ValidAt p s) (v' : (refit h c).ValidAt p s) (w : x.Growth U h.A c.A) :
    x.Enlarges U h.A c.A p s F m :=
  ⟨w,v.gx,v'.gx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
