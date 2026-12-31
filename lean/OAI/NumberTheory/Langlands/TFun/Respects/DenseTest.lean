module

public import OAI.NumberTheory.Langlands.TFun.Test
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.AFExact

/-! Test monoidality on subquotient-dense generators. -/

public section

namespace OAI.NumberTheory.Langlands.TFun.Respects

open scoped Ac

variable {B C D : Ac} [Tensor B] [Tensor C] [Tensor D] [Abel C] [Abel D]
  {F G : TFun C D} {a : AT F.toAF G.toAF}

theorem of_dense (i : TFun B C) (d : i.toAF.SubquotDense)
    (ex : ∀ X : C, (tLeft X).Exact) (hf : F.toAF.RightExact) (hg : G.toAF.LeftExact)
    (h : (i.seq F).Respects (i.seq G) (a.pre i.toAF)) :
    F.Respects G a := by
  have ex' (Y : C) : (tRight Y).Exact :=
    (ex Y).of_iso ⟨tBraid Y, fun _ => tBraid_nat ..⟩
  refine ⟨?_, h.pre_unit i⟩
  intro X Y
  obtain ⟨X', U, j, p, hj, hp⟩ := d X
  obtain ⟨Y', V, k, q, hk, hq⟩ := d Y
  have hm : (j ⊗ₐ k).Monic := by
    rw [← wr_seq_wl]
    exact ((ex' _).map_monic hj).seq ((ex _).map_monic hk)
  have he : (p ⊗ₐ q).Epic := by
    rw [← wr_seq_wl]
    exact ((ex' _).map_epic hp).seq ((ex _).map_epic hq)
  exact .of_epic p q (hf.map_epic he) (.of_monic j k (hg.map_monic hm) (h.pre_mulTest i X' Y'))

end OAI.NumberTheory.Langlands.TFun.Respects
