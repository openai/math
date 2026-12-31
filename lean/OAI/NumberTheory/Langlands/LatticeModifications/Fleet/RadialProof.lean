module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.TradeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DeskLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Turnstile

/-!
# Single-worker pricing law

Axial charge delivery as in P4 `rates:coordinate` (from exact
offers on the pin bands). See `Pin.SupplyProof` for band availability.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet
open Filter

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {f : Fleet R p}

lemma isRadial [HaveKinematics] (h : f.TradeLaw) (k : ∀ᶠ m in comap Micro.M atTop, f.Shops m) :
    f.IsRadial S := by
  intro x B g width hb hg hw
  filter_upwards [h S.chassis,k,Pin.cutter S.chassis x,Micro.giant,
    Micro.wrap hb,Micro.wrap hg,Micro.wrap hw] with m tr sh cut hm b g w
  intro _ _ _ _ _ _ _ _ D hD
  exact Pin.radial (tr hD) (sh hD) cut hm b g w

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
