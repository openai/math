module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Arrow
public import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Split
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic

/-!
# Lift subdivision structure

At a single good grid, checking all evaluations split as advertised suffices to get
the split structure even in the tri category.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open Pair
open scoped Ac

variable {s : Format}
  {D : TriCat.{0}} {E : Ac.{0}} [Abel E]
  {R : Screen s D E}
  {M : Type*} [GeneralizedBooleanAlgebra M]

theorem Splits.of_pre {V V' : E} {T : M → E}
    {β : ∀ a, M → Mor V (T a)} {f : Mor V' V}
    (h : Splits (fun a c => f ≫ₐ β a c)) (hf : f.Epic) : Splits β where
  add a := ⟨hf.cancel.mp ((h.add a).bot.trans (Mor.seq_zero ..).symm),
    fun _ _ d => hf.cancel.mp (((h.add a).add d).trans (Mor.seq_add ..).symm)⟩
  supp a c := hf.cancel.mp (h.supp a c)
  ext e := h.ext fun c => by rw [Mor.seq_assoc, Mor.seq_assoc,e]
  connects a b := ⟨_, fun c => hf.cancel.mp ((Mor.seq_assoc ..).symm.trans (h.send a b c))⟩

theorem Generates.of_pre {V V' T : E} {I : Type*} {β : I → Mor V T} {f : Mor V' V}
    (h : Generates (fun a => f ≫ₐ β a)) : Generates β :=
  fun S e => h S fun a => (Mor.range_seq_le ..).trans (e a)

theorem liftSplit [Measured E] [LengthComplete E] [Finite s.Label]
    (h : R.grid.Good) (one : Draft.OneGrid R)
    {A : D.ac} {T : M → D.ac} {β : ∀ a, M → Mor A (T a)}
    (src : R.grid.Pos A) (pos : ∀ a, R.grid.Pos (T a))
    (gen : ∀ a i, Generates (fun c => (R.view i).map (β a c)))
    (split : ∀ i, Splits (fun a c => (R.view i).map (β a c))) : Splits β where
  add a := ⟨h.hom_ext src (pos _) fun i =>
      ((split i).add a).bot.trans (AF.map_zero ..).symm,
    fun _ _ d => h.hom_ext src (pos _) fun i =>
      (((split i).add a).add d).trans (AF.map_add ..).symm⟩
  supp a c := h.hom_ext src (pos _) fun i => (split i).supp a c
  ext e := h.hom_ext (pos _) (pos _) fun i =>
    (gen _ i).ext fun c =>
      ((R.view i).map_seq ..).symm.trans
        ((congrArg (R.view i).map (e c)).trans ((R.view i).map_seq ..))
  connects a b := (lift h one _ _ src (pos a) (pos b) (gen a)
    fun i => (split i).connects a b).exists

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
