module

public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark
public import OAI.NumberTheory.Langlands.PriceCost

import OAI.NumberTheory.Langlands.MassBasic

/-!
# Ward budget for a till

Uniform phase band and mass bound at base, plus a cost allowance
`K*δ` for the top scalar arrow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open Lab Collapse CategoryTheory

variable {σ : Type} {L : Lab σ} {d : Direction L} (T : Till d)

abbrev spot := T.home.P.price d.cone.base
def loss (x : T.home.C.Obj) := T.spot.cost ((T.mark d.desk.top).arrow x)

structure Vested (x : T.home.C.Obj) (K δ : ℝ) : Prop where
  band : T.spot.Ioc (-K) K x
  mass : T.spot.mass x ≤ K
  loss : T.loss x ≤ K * δ

variable {T} {x y : T.home.C.Obj}

lemma loss_iso (i : x ≅ y) : T.loss x = T.loss y := by
  unfold loss
  rw [← T.spot.cost_iso_comp i.hom, Mark.naturality, T.spot.cost_comp_iso]

lemma Vested.iso {K δ} (v : T.Vested x K δ) (i : x ≅ y) : T.Vested y K δ :=
  ⟨⟨T.spot.high_iso v.band.1 i, T.spot.low_iso v.band.2 i⟩,
   (T.spot.mass_iso i).symm.trans_le v.mass,
   (loss_iso i).symm.trans_le v.loss⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Till
