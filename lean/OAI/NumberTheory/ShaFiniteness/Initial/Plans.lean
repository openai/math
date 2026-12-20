module
public import OAI.NumberTheory.ShaFiniteness.Initial.Play
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Price
public import OAI.NumberTheory.EllipticRank.Desk.Album

/-!
# Play prices and universal production
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

/-- Finite-row strengthened branch pricing. -/
def Play.Paid (u : Play) : Prop := ∀ n, PriceN u.z.toPlates n

def Plans : Prop :=
  ∃ κ : ℝ, 10^12 ≤ κ ∧ ∀ (u : Setup), u.κ = κ → ∀ (p : XTR.Concert),
    ∃ x : Play, x.toSetup = u ∧ x.Paid ∧ Nonempty (Album x.z p)

end OAI.NumberTheory.ShaFiniteness.Init
