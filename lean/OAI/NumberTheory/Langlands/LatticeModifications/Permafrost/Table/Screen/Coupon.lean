module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Reading

import OAI.NumberTheory.Langlands.PriceCuts

/-! # Quote to coupon -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {H : T.Sky} {e : Spool f U}

open Filter

variable (C : Screen H e) {p q : T.Pulse}

lemma coupon [TundraLaw]
    (hp : H.y p) (core : T.YP e p) (n : ℚ)
    (fee : ℂ) (q : quoteFee C.y C.ψ p n fee) :
    ∃ Z, ∃ g : Mor Z (C.y.hall.w (tUnit _)), Coupon C.y core n g ∧
      C.game.ψ (C.y.hall.cat.unpack Z) -
        C.game.ψ (C.y.hall.cat.unpack (C.y.hall.w (tUnit _))) =
        C.φ fee := by
  obtain ⟨Z,g,hg,val⟩ := q
  obtain ⟨i,hi⟩ := (C.tundra hp).coupon C.y
  refine ⟨_,_,fun σ h => hi core σ h g hg,?_⟩
  have e : C.game.ψ (C.y.hall.cat.unpack C.y.O.seed) =
      C.game.ψ (C.y.hall.cat.unpack (C.y.hall.w (tUnit _))) := C.charge.iso i.untri
  rw [← e, ← val, map_sub]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen
