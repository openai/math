module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer

/-!
# Credits when entering a wider palette

A funds estimate, a fee-preserving function on the paid/XP wedge,
and the checkout criterion are enough.

No twin compatibility needed: pulling back only exact readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory DG Lab
open Venue (Writer)
set_option autoImplicit false

class CouponLaw : Prop where
  pull {ι κ ι' κ' : Type} [Finite κ] {L : Lab ι} {M : Lab κ} {L' : Lab ι'} {M' : Lab κ'}
    {A : Scene L} {B : Scene L'} {m : Seal.Mode}
    {p : Route ι κ} {p' : Route ι' κ'}
    {X : Gadget A M} {Y : Gadget B M'} :
    Valid m p X → Valid m p' Y →
    ∀ {a : Route ι ι'} {b : Route κ κ'},
      b.comp p = p'.comp a →
    ∀ {f F}, (A.sec m).Passport (B.sec m) a 1 f →
      X.V.Passport Y.V b 1 F →
    ∀ e : Graph.Map A.seed B.seed,
      Nonempty ((A.gen m).post f.h ≅ (B.gen m).pre e) →
      Nonempty (X.g.post F.h ≅ Y.g.pre e) →
    ∀ {k k' : ℝ},
      (∀ q, Y.V.Funds (p' L'.base) k' q → Y.V.Funds (p' (a L.base)) k q) →
    ∀ {w : Writer κ} {y},
      Credit m p' Y (some (Venue.promote b w)) k' y →
      Credit m p X (some w) k (y ∘ f.obj)

end OAI.NumberTheory.Langlands.LatticeModifications.BP
