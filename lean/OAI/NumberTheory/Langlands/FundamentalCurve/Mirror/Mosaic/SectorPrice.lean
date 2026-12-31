module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.Sector

/-! Sector union prices. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code
open scoped Ac Space

set_option autoImplicit false

variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X : C}


namespace Mosaic
variable [LengthComplete C]
variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable [PhaseLaws] [TorsionLaws] [Random.API]
variable {L : Type} [AddCommGroup L] (a : Mosaic L X)


omit [LengthComplete C] [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
  [TorsionLaws] [Random.API] [Measured C] in
lemma disjoint {A B : Finset a.ι} (h : Disjoint A B) :
    A.sup a.sector ⊓ B.sup a.sector = ⊥ := by
  refine bot_unique fun x hx => Sb.mem_bot.mpr ?_
  apply Fold.ext a.split
  intro i
  rw [Mor.map_zero]
  have hs (F : Finset a.ι) (hi : i ∉ F) : F.sup a.sector ≤ (a.split.proj i).pull ⊥ :=
    Finset.sup_le (fun j hj _ hz => Sb.mem_bot.mpr
      (a.proj_other (fun e => hi (e ▸ hj)) hz))
  by_cases g : i ∈ A
  · exact Sb.mem_bot.mp (hs B (Finset.disjoint_left.mp h g) hx.2)
  · exact Sb.mem_bot.mp (hs A g hx.1)

open scoped Classical

omit [PhaseLaws] [TorsionLaws] [Random.API] in
private lemma super (x : L) {A B : Finset a.ι} (h : Disjoint A B) :
    a.degree x (A.sup a.sector) + a.degree x (B.sup a.sector) ≤
      a.degree x ((A ∪ B).sup a.sector) := by
  have k := (a.degree x).supermod (A.sup a.sector) (B.sup a.sector)
  simpa [a.disjoint h,Finset.sup_union] using k


lemma degree_sup (x : L) (A : Finset a.ι) :
    a.degree x (A.sup a.sector) =
      ↑(∑ i ∈ A, (a.q i x : ℝ)*len C (a.piece i)) := by
  have lower (B : Finset a.ι) :
      ↑(∑ i ∈ B, (a.q i x : ℝ)*len C (a.piece i)) ≤ a.degree x (B.sup a.sector) := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i B hi ih =>
      rw [Finset.sum_insert hi,EReal.coe_add,← a.rk_sector i,←a.degree_sector]
      simpa using (add_le_add le_rfl ih).trans
        (a.super x (Finset.disjoint_singleton_left.mpr hi))
  refine le_antisymm ?_ (lower A)
  apply (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
  refine (add_le_add le_rfl (lower Aᶜ)).trans
    ((a.super x disjoint_compl_right).trans_eq ?_)
  rw [Finset.union_compl,a.sup_sector,a.degree_top,← EReal.coe_add,A.sum_add_sum_compl]
  rfl

end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
