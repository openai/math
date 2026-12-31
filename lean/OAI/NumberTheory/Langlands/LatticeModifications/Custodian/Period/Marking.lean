module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Claim

/-!
# Following coupon markings

A marking indicates acceptable plates for one fee, chipped in
n pieces. Announced yearwise on badges. The canonical marking
marks each payable badge with its sticker.

A period follows a marking if in typical episodes, marked
plates are full whenever that price is live for the given badge.

If, horizontally, a second period follows a first period's
markings, this allows us to compare plates and to authorize
moves simultaneously.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  {q : Period s h O}

abbrev Marking (g : I → Mirror.Gear) :=
  ℕ → ∀ i : I, Badges → ∀ X : (g i).N, (g i).c.Cut X → Prop

variable (q)

def marking (a : O.Fee) : Marking h.gears :=
  fun n i α _ c =>
    q.ok i α ∧
    Sync (h i).c.Cut c (q.booklet.sticker (q.year i) α ((n : ℝ)⁻¹ • a) i)

def Follows (m : Marking h.gears) (a : O.Fee) : Prop :=
  ∀ᶠ t in s.U.f, ∀ α, q.ok t α → ∀ n : ℕ, 0 < n →
    O.Live (q.pigment α) ((n : ℝ)⁻¹ • a) →
    ∀ E, (∀ᶠ i in (q.year t).f, m n i α _ (E i)) →
      (q.wallet t α).Full ((n : ℝ)⁻¹ • a) E

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
