module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Paint

/-!
# Gear issuance on the token
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open Emolument Supply Custodian Lander Filter

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable (v : Vigil x U y)

variable {i j : I} {h : ℝ} {b : Tokens}

/-- Actual dispatch arrow on this word. -/
abbrev chute (j : I) (b : Tokens) :=
  (v.gear j).c.ev.map ((v.k j).send b.pay)

abbrev coupon (j : I) (b : Tokens) (d : v.Copy) :=
  (chute v j b).push (((v.k j).stamp b.pay).sp (matter v d j b))

lemma raw_seen (s : v.Seen j b) (d : v.Copy) :
    Sync (v.a.lamps j).Cut ((v.raw d).cut j b) ((v.a.h j).showCut (coupon v j b d)) :=
  (reseat_sync (g := v.gear j) s.wire.symm (coupon v j b d)).map id
    (fun _ => (v.a.h j).showCut)

lemma chute_good (bk : v.Backed i j h) (s : v.Seen j b) :
    (chute v j b).Epic ∧
      (chute v j b).ker = ((v.k j).stamp b.pay).sp (native v.k b.pay j) := by
  have roster := (bk.bands s.enrolled).subset
  obtain ⟨g,eq⟩ := bk.sparks.epi _ roster
  refine ⟨Mor.Epic.of_seq (f := (v.gear j).c.ev.map g) ?_, bk.sparks.ker _ roster⟩
  unfold chute
  rw [← AF.map_seq, eq, AF.map_aid]
  exact (IsoA.refl _).hom_epic

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
