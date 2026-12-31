module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear

/-! # Gear of a licensed evaluation -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
open Pair.Illum DG

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {S : Test ι} {G : Graph}
variable {C : DGCat.{0}} [Stable C] {M : Metal} {R : Roll G S.Packet M.C.Obj}
    {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}

/-- Gear of evaluation. -/
abbrev gear (w : Watch d M R p g) (x : S.Packet) : Gear C M.C :=
  (Gear.ofMap w.view).seq (Gear.ofStrict (S.atPacket M.C x))

end OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
