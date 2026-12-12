module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Pairing

/-!
# Wire law in a licensed furnace (includes the cold model)

Version of Drift even for the inner-varying data in a cold model.
We actually get it for warm too.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open Filter Topology Screen
open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice

variable {ι : Type}

structure Wind [OperatorBounds] (C : PriceSystem ι) : Prop where
  actual {X : Safe C.mood} {c} (hc : X.HasRate c) (a u r s : Drop C.mood)
    (d : Booth ((a.wire X).shift r.seq) ((u.wire X).shift s.seq)) :
    Tendsto (fun i => d.quoteAt i (C.wheel i) 0) C.U (𝓝 (normalBid c a.lim u.lim r.lim s.lim))
  sharp {X : Safe C.mood} {c} (hc : X.HasRate c) (a : Drop C.mood) : (live C).Sharp (a.wire X)
  displacement {X : Safe C.mood} {c} (hc : X.HasRate c) (a u : Drop C.mood) :
    let x := (live C).cell (a.wire X)
    let y := (live C).cell (u.wire X)
    let variance := c * (a.lim - u.lim)^2
    vol x = 0 ∧ call x y = normalCall variance ∧ dist x y ^ 2 = variance
  tensor {X Y : Safe C.mood} {c d} (hc : X.HasRate c) (hd : Y.HasRate d) (a : Drop C.mood) :
    (live C).cell (a.wire X) ⊠ (live C).cell (a.wire Y) = (live C).cell (a.wire (X ◇ Y))

def PairedWireLaws : Prop :=
  OperatorBounds ∧ ∀ [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} {L : ℕ}, Pairing C b v → FlagTemplateLaws C →
    C.fire.Allows L → 1 < L → Wind C

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
