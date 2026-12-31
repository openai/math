module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Recorded
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
# Bare repetition + sample data
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

/-- Bare sample service. -/
structure RecordLaw (K : Ac.{0}) [Tensor K] [Serre.Available.{0}] (c : Seal.Mode) : Prop where
  echo {I J : Type} {S : Theme I} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {f : V.Reindex U} {p s F m} :
    x.Again f p s F m →
    (x.scene U F m).Points c ((x.pull f).venue V c F (m.pull f)) (.id _)
      (x.recast c f F m) 1 ((bareDepot K c).echo x f F m)
  recorded {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
      {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m} :
    x.Choir π p s F m → Recorded c π x F m
  joint {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
      {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m} :
    x.Choir π p s F m → (∀ᶠ i in U.f, (x i).Wide) → Joint c π x F m
  scanRules {I L : Type} {U : UFrame I} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {S : Theme I} {x : Years K S} {π : (W.bind Z).Reindex U} {p s} :
    (bareDepot K c).ScanRules x π p s
  nested {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {p s}
    {J : Type} {V : UFrame J} {J' : J → Type} {V' : ∀ j, UFrame (J' j)}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (V.bind V').Reindex U} {r : (W.bind Z).Reindex V} {F m} :
    let D := bareDepot K c
    let σ := π.comp (r.spreadsSample V')
    let stack : Lab.Stack W Z V (orth F) := ⟨r,(D.crowd x π F m).A⟩
    x.Choir π p s F m → x.Choir σ p s F m → (∀ᶠ i in W.f, (Z i).CI) →
    CommSq (D.scan x σ F m) (D.scan x π F m)
      ((D.crowd x σ F m).bup.send stack.N id
        (fun i => D.scan (W := Z i) (Z := fun j => V' (r ⟨i,j⟩))
          (x.pull (σ.piece i)) (.id _) F (m.pull (σ.piece i))))
      stack.split

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
