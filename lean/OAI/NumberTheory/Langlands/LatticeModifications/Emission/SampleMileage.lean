module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill

/-!
# Drawing ribbon from scan: specification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open DG Lab Supply

class SampleMileage (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  scan [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I L : Type} {H : L → Type} {S : Theme I}
    {U : UFrame I} {W : UFrame L} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {k : TFun N K} {π : (W.bind Z).Reindex U} {p s F m}
    (h : x.Hum k) (c : Seal.Mode)
    {q : ∀ i, (((bareDepot K c).crowd x π F m).C i).Obj → ℂ} :
    (∀ᶠ i in W.f, (Z i).CI) →
    x.Choir π p s F m →
    Venue.Purse (L:=orth F) W ((bareDepot K c).crowd x π F m).A (orth F).base q →
    (∀ᶠ i in W.f, q i ∈ ((h.pull (π.piece i)).rail (Z i) c F (m.pull (π.piece i))).ribbon) →
    Venue.bill (A:=x.venue U c F m) W ((bareDepot K c).crowd x π F m).A
      ((bareDepot K c).scan x π F m) q ∈ (h.rail U c F m).ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
