module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Dose

/-! # The graph core -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records} {G : Face} {h : Perch x U F G m}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V F G n}
variable {X : h.X ⟶ h'.X}

abbrev axle (X : h.X ⟶ h'.X) {w : Wing h.net h'.net} (c : Crosses X w) :
    Perch.Core X where
  J := w.core
  map := w.left
  fixture := c.fixture
  bend := ⟨w.right,w.peg,w.tip⟩
  carry := c.carries.map fun i => ⟨i.iso,i.isIso,i.commute⟩

/-- Straight core with identity peg. -/
abbrev shaft (X : h.X ⟶ h'.X) {f : h.net.Map h'.net}
    (w : Linked X f) (q : Quiet h'.ex V F n) : Perch.Core X :=
  axle X (w.crosses q)

lemma shaft_back {f : h.net.Map h'.net} {w : Linked X f} {q : Quiet h'.ex V F n}
    (z : Fixture _ h'.posGen f) :
    Perch.Core.Back (shaft X w q) :=
  ⟨z,fun _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
