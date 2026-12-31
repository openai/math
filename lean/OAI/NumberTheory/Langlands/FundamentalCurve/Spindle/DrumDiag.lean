module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumPlus
import OAI.NumberTheory.Langlands.AbelShear

/-!
# Diagonal via column shear
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}

open bip

attribute [local instance_reducible] Sheet.col

omit [Tensor C] in
private lemma shearOn (R : RelA X Y) :
    OnRel (shear (aid X)) (shear (aid Y)) (R.prod R) (R.prod R) := by
  intro x y
  simp only [RelA.prod_rel, ← Mor.seq_apply,shear_hom_fst,shear_hom_snd,Mor.seq_aid,Mor.add_apply]
  refine and_congr_right fun h => ⟨fun k => ?_, fun k => R.add k h⟩
  simpa using R.sub k h

omit [Tensor C] in
private lemma shearGraph :
    (shear (aid X)).sub ((⊤ : Sb X).prod ⊥) = (aid X).graph := by
  ext x
  rw [IsoA.mem_sub]
  simp [shear, ← sub_eq_add_neg,sub_eq_zero]
  exact eq_comm

private lemma shearId {D : Ac} (Z : D) :
    (shear (aid Z)).hom = aid _ + fst ≫ₐ inr := by
  apply bip.ext_in <;> simp [Mor.add_seq,Mor.seq_assoc]

private lemma tiedShear (s : Sheet S X) (c : Col) :
    Tied s (c.plus c) (c.plus c) (shear (aid _)).hom (shear (aid _)).hom := by
  rw [shearId,shearId]
  exact (Tied.id ..).add ((Tied.projLeft ..).seq (Tied.right ..))

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma Drum.Good.diag {d : Drum S ι X Y} (h : d.Good) (c : Col) :
    (d.col (c.plus c)).reg (aid _).graph ∧ (d.col (c.plus c)).cash (aid _).graph = 0 := by
  let h' := h.col (c.plus c)
  have g : Groove (d.col (c.plus c)) (d.col (c.plus c))
      (shear (aid _)) (Equiv.refl _) (Equiv.refl _) :=
    ⟨fun i => ((tiedShear ..).recut (a := shear (aid _)) (shear (aid _)).hom_inv).rebill
      (h'.cell i) (shearOn _)⟩
  rw [← shearGraph,g.reg]
  have k := (d.reg_prod _ _).mpr ⟨(h.col c).top,(h.col c).bot⟩
  refine ⟨k,?_⟩
  rw [g.cash h' h' k,h.cash_prod (h.col c).top (h.col c).bot,
    (h.col c).cash_top, Drum.cash_bot,add_zero]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
