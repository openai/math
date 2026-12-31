module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Stair
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.MeasureTheory.Langlands.Accrues

/-!
# Layer tables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open GaloisReciprocity

variable {K : Sky} {S : Static} {F : Surface K S}
  {X Y : Shape K} {A : Alphabet}

/-- A partition by regular masks for building drives. -/
structure Grid (X : Shape K) (ι : Type) [Fintype ι] where
  piece : ι → Shape K
  regular : X.Regular
  piece_regular (i) : (piece i).Regular
  part : X.Partition piece

namespace Grid

open MeasureTheory.Langlands

variable {ι : Type} [Fintype ι] (U : Grid X ι)

def table (F : Surface K S) (d : ι → S.Flag A) : (F.slot X).Cut A :=
  ⨆ i, F.into (U.part.mask i).starts (Surface.stair F (U.piece i) (d i))

theorem eq_table (hf : F.SlotLaw) (d : ι → S.Flag A) (z : (F.slot X).Cut A)
    (h : ∀ i, (F.proj U.part i).cut z = Surface.stair F (U.piece i) (d i)) :
    z = U.table F d := by
  have e := hf.sup_into_proj U.part z
  simpa only [h, Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos, table] using e.symm

theorem proj_table (hf : F.SlotLaw) (d : ι → S.Flag A) (i : ι) :
    (F.proj U.part i).cut (U.table F d) = Surface.stair F (U.piece i) (d i) := by
  obtain ⟨z, hz⟩ := (hf.split U.part).onto (fun j ↦ Surface.stair F (U.piece j) (d j))
  rw [← U.eq_table hf d z hz]
  exact hz i

theorem finite (hf : F.SlotLaw) (he : K.BasicEnergy) (d : ι → S.Flag A) :
    F.xi (U.table F d) ≠ ⊤ := by
  rw [Surface.xi, sub_eq_add_neg, ← EReal.coe_neg]
  refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
  refine ne_of_lt ((hf.bill_le_proj U.part U.regular U.piece_regular _).trans_lt
    (lt_top_iff_ne_top.mpr (EReal.add_ne_top ?_ (EReal.coe_ne_top _))))
  let c (i : ι) := (U.piece i).energy + (U.piece i).otherMass * (U.piece i).mass
  refine ne_of_lt (lt_of_le_of_lt ?_ (EReal.coe_lt_top (∑ i, c i)))
  rw [ereal_coe_sum]
  exact Finset.sum_le_sum (fun i _ ↦ by
    rw [U.proj_table hf]
    exact hf.bill_stair he (U.piece_regular i) (d i))

end Grid
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
