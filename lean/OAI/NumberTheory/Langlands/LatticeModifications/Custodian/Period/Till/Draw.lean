module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Shared.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till

/-!
# Drawing on two mounted tills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till

open Filter PIT Supply Lander Wall Teller
open Pillar (Orchard Annual Cash addC Button)
open scoped Ac

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v w : Viewer M} {h : Holders v.lamp} {g : Holders w.lamp}
    {P : Counter S s.F}
    {a : Till s v h P} {k : a.era.Mount g} {u : ℝ → Sun M}

abbrev resize (a : Till s v h P) {w : Viewer M} {g : Holders w.lamp}
    (k : a.era.Mount g) (u : ℝ → Sun M) : Till s w g P :=
  ⟨_,_,a.era.mounted k,a.price,u⟩

structure Twin (a : Till s v h P) {w : Viewer M} {g : Holders w.lamp}
    (k : a.era.Mount g) : Prop where
  paired : a.era.Paired k
  wide : a.era.W ≤ k.W
  mask : v.mask = w.mask
  eye : ∀ᶠ i in s.U.f, ∃ t : Lamp.Prefix (v.lamp i) (w.lamp i) (a.era.W / k.W) 1,
    ∀ {X} (E : (h i).c.Cut X), t.dial.copy t.eq ((h i).showCut E) =
      (g i).showCut (copyCut (lock h i) (lock g i) E)

class DrawLaw : Prop where
  shared
    {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v w : Viewer M} {h : Holders v.lamp} {g : Holders w.lamp}
    {P : Counter S s.F}
    {a : Till s v h P} {k : a.era.Mount g} {u : ℝ → Sun M} :
    a.Opened → (a.resize k u).Opened → a.Twin k →
    a.deposit.Shared (a.resize k u).deposit (a.era.W / k.W)

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
