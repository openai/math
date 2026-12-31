module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
public import OAI.NumberTheory.Langlands.LatticeModifications.Covers
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License

/-!
# Joint origin comparison across ages

Enlarge the deck and records (Augment, with no change of scale). At an atlas in the
larger deck, if both its origin packet and its box-zero packet belong also to the
smaller, we have *matching raw comparisons*, inverted in both testers.

These raw comparisons give e.g. comparison of evaluations via common pencils
anchored to an individual common packet.

Economic testers here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Emission _root_.CategoryTheory Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face}

def Drawn {m n : T.Records} {s t}
    (sm : (x.edict m U F).program.ok s)
    (tm : (x.edict m U F).program.ok t)
    (sn : (x.edict n U F).program.ok s)
    (tn : (x.edict n U F).program.ok t) :=
  let a := (x.edict m U F).program
  let b := (x.edict n U F).program
  ∃ f g, a.Go false s t f ∧ b.Go false s t g ∧
    (∀ᶠ i in U.f, (f.val i ()).Twin (g.val i ())) ∧
    IsIso (a.test.gen.map (a.arrow ⟨_,sm⟩ ⟨_,tm⟩ f)) ∧
    IsIso (b.test.gen.map (b.arrow ⟨_,sn⟩ ⟨_,tn⟩ g))

class BowLaw : Prop where
  tied {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    [Serre.Available.{0}]
    {x : Years K T} {U : UFrame I} {P r D D' F m n}
    (h : x.Age U P r D F m) (k : x.Age U P r D' F n)
    (u : Theme.Records.Augment U F m F n 1)
    {s t}
    (sm : (x.edict m U F).program.ok s)
    (tm : (x.edict m U F).program.ok t)
    (sn : (x.edict n U F).program.ok s)
    (tn : (x.edict n U F).program.ok t)
    {σ : Type} [Finite σ] {d : σ → ℕ}
    {A : Atlas (x.machine n) d} {o θ R}
    (l : A.Licit (x.edict n U F) o θ R)
    (origin : s = ⟨A.origin,o⟩)
    (point : t = A.sheet o θ 0) :
    Drawn sm tm sn tn

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
