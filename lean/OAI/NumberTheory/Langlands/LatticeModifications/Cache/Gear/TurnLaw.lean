module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.RailLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Proxy

/-! # Inclining at any layout -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {n : S.Records} {p : x.Buttons} {s : ℕ → ℕ} {A : x.Layouts}

omit [Serre.Available] in
lemma incl_resize (a : Filter.Eventually (fun i => (A i).Valid) U.f)
    (b : x.Incl U p s F m n 1) :
    (x.resize A).Incl U p s F m n 1 :=
  let ⟨_,u⟩ := b.src
  let ⟨_,v⟩ := b.tgt
  ⟨⟨_,u.resize _ a⟩,⟨_,v.resize _ a⟩,b.aug⟩

omit [Serre.Available] in
lemma rev_resize (a : Filter.Eventually (fun i => (A i).Valid) U.f)
    (b : Reversible x U p s F m n) :
    Reversible (x.resize A) U p s F m n :=
  let ⟨_,_,u,v,r⟩ := b
  ⟨_,_,u.resize _ a,v.resize _ a,r⟩

lemma ready_includes (g : Includes x U F m n)
    {l} (h : (x.garden U F m).Ready l) :
    (x.garden U F n).Ready l :=
  (proxy_grown (x.lot U F n) _).mp (g.grown ((proxy_grown (x.lot U F m) _).mpr h))

class TurnLaw : Prop where
  fixture {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {n : S.Records} {p : x.Buttons} {s : ℕ → ℕ} (g : Includes x U F m n) :
    x.Incl U p s F m n 1 →
    Reversible x U p s F m n →
    Fixture _ (pos x U F n) g.graph

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
