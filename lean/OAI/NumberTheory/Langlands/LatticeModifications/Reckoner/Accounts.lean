module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
public import OAI.NumberTheory.Langlands.Spigot.SpigotMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac
open Dust
set_option autoImplicit false

variable {K N P : Ac.{0}} [Tensor K] [Tensor N] [Tensor P]
variable {m : Mill K Badge} {G : TFun K N}
variable (g : Chart m G) (J : TFun N P)

abbrev pairSpin (m : Mill K Badge) (H : Finset Badges) (j : Badges) :
    Spigot (bip (m.b.v j) (m.b.v j)) :=
  ⟨_, m.r.turn H j⟩

local notation "f" => g.map J

/-- Read a Chart physically. Quantitative alignment of recipes under any `J`,
including upgrading, multiplication, columns. -/
structure Accounts : Prop where
  book : (f).book = g.book.map J
  ordinary (A) : (f).weave.ordinary A = J.map (g.weave.ordinary A)
  mult (c d e) : (f).weave.mult c d e = (J.mul ..).hom ≫ₐ J.map (g.weave.mult c d e)
  coord (c i) : (f).weave.coord c i = J.map (g.weave.coord c i) ≫ₐ (J.mul ..).inv
  carrier : (f).mill.r.book = g.mill.r.book.map J
  spin (H j) : pairSpin (f).mill H j =
    ((pairSpin g.mill H j).map J.toSTFun).post (J.bipIso ..).hom
  column (c) :
    ∃ b : Mor (J (g.mill.cell c).col) ((f).mill.cell c).col,
    ∃ t : Mor (J (g.mill.cell c).row) ((f).mill.cell c).row,
      b.IsIso ∧ t.IsIso ∧
      J.map (g.weave.inc c) ≫ₐ b = (f).weave.inc c ∧
      b ≫ₐ (f).weave.retract c = J.map (g.weave.retract c) ∧
      J.map (g.mill.cell c).d ≫ₐ t = b ≫ₐ ((f).mill.cell c).d ∧
      J.map (g.col c).down ≫ₐ b = ((f).col c).down ∧
      b ≫ₐ ((f).col c).up = J.map (g.col c).up

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
