module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClipLoan
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RecordLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ClipNest

/-! # Minimal scan criteria -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT DG _root_.CategoryTheory _root_.Filter Supply Lab

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I L : Type} {U : UFrame I} {W : UFrame L}
  {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {S : Theme I} {x : Years K S}
  {π : (W.bind Z).Reindex U}
  {p : x.Buttons} {s : ℕ → ℕ} {F G : Face} {m n : S.Records}
  {c : Seal.Mode}

structure Archive (c) (π : (W.bind Z).Reindex U) (x : Years K S) (s) (F) (m) : Prop
    extends Recorded c π x F m where
  inStock : (x.repeatBook π F m c).Stock (F.light s)
  dense : (x.scene U F m).Dense c ((x.clips π F m).forget F.plainHead.eff)
  ice : (x.scene U F m).Dense c ((x.clips π F m).eraseIce.box (.id _))

class AlbumLaw : Prop where
  ready {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S} {p s F m} (c : Seal.Mode) :
    x.Grown U p s F m →
    (x.scene U F m).Ready ∧ (x.venue U c F m).P.Bench (F.light s)
  archive {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m} (c : Seal.Mode) :
    x.Choir π p s F m → Archive c π x s F m
  echo {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I J : Type} {S : Theme I} {U : UFrame I} {V : UFrame J}
    {x : Years K S} {f : V.Reindex U} {p s F m} (c : Seal.Mode) :
    x.Again f p s F m →
    (x.scene U F m).Points c ((x.pull f).venue V c F (m.pull f)) (.id _)
      (x.recast c f F m) 1 ((bareDepot K c).echo x f F m)

abbrev Years.scan (x : Years K S) (π : (W.bind Z).Reindex U) (F) (m) (c) :
    (x.venue U c F m).C ⟶ (x.repeatBook π F m c).book.C :=
  (bareDepot K c).scan x π F m

namespace Archive

variable (a : Archive c π x s F m)
include a

theorem passport :
    (x.venue U c F m).Passport (x.repeatBook π F m c).book (.id _) 1 (x.scan π F m c) :=
  a.sampled.toPassport

theorem samples :
    (x.clips π F m).Samples (eff := F.plainHead.eff) (x.repeatBook π F m c)
      ((x.scene U F m).gen c) (x.clipRows π F m c) (x.scan π F m c) :=
  a.sampled.samples

end Archive
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
