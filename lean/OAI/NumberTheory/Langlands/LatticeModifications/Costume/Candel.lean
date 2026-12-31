module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Torch currency
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open scoped Ac
open Supply PIT Emission Filter

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}

namespace Treasury

variable {x : Costume E S} (r : x.Treasury) (v : x.View)

@[instance_reducible]
def torch : XP.Torch (x.year v) (x.lamp v) where
  cut m c k A := if k then ⊥ else if c = 0 then ⊤ else r.coupon v m c A
  punch := r.mint

lemma Sound.joins {r : x.Treasury} (h : r.Sound) (F) (m) :
    (r.torch v).Joins F m (x.buttons v) := by
  intro A _ _ _ w hw
  change r.mint m 0 A w
  simpa only [mint_zero h] using! hw

end Treasury

namespace Yearly

variable {I : Type} {T : Theme I}

abbrev Treasuries (x : Yearly E T) := ∀ i, (x i).Treasury

namespace Treasuries
variable {x : Yearly E T} (r : x.Treasuries) (v : ∀ i, (x i).View)

@[instance_reducible]
def narrow : XP.Narrow (x.years v) := fun i => (r i).torch (v i)

lemma flat (U : UFrame I) (F) (a) (m : T.Records) :
    XP.Flat (m.station U F) a ((r.narrow v).duo F a m) where
  zone := rfl
  low c := by
    funext i A
    exact (Mor.zero_push ..).symm
  zero := by
    funext i A
    rfl

end Treasuries
end Yearly
end OAI.NumberTheory.Langlands.LatticeModifications.Costume
