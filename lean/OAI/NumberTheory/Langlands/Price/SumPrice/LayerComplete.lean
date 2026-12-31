module

public import OAI.NumberTheory.Langlands.Price.SumPrice
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.SeqPointwise
import OAI.NumberTheory.Langlands.Price.SeqMap

/-!
# Completeness of a pointwise sum price
-/

namespace OAI.NumberTheory.Langlands.Price.SumPrice

open DG

variable {K : Shape} [Fintype K.Obj] {D : DGCat.{0}} [Stable D]
    {P : K.Obj → Price D.triCat} {Q : Price (K ⤇ D).triCat}
    (s : Q.SumPrice P (fun i => (vert D i).h))

include s in
public theorem pointwise_complete (h : ∀ i, (P i).Complete) : Q.Complete := by
  refine ⟨directComplete_iff_seq.mpr ?_, inverseComplete_iff_twr.mpr ?_⟩
  · intro X hx
    have v i := hx.post (s.mapBounded i)
    have c i := (h i).directComplete
    obtain ⟨Y,f,r⟩ := seq.exists_colim_pointwise (X := X) (fun i =>
      let ⟨Z,g,l⟩ := (c i).seqConv (v i); ⟨Z,g,l.isColim (c i)⟩)
    refine ⟨Y,f,(seq.isColim_pointwise r).isConst,hx.bounded,s.tendsto_cost (fun i => ?_)⟩
    simpa only [atV_post] using (((v i).conv_iff (c i)).mpr (r i)).error
  · intro X hx
    have v i := hx.post (s.mapBounded i)
    have c i := (h i).inverseComplete
    obtain ⟨Y,f,r⟩ := twr.exists_lim_pointwise (X := X) (fun i =>
      let ⟨Z,g,l⟩ := (c i).twrConv (v i); ⟨Z,g,l.isLim (c i)⟩)
    refine ⟨Y,f,(twr.isLim_pointwise r).isConst,hx.bounded,s.tendsto_cost (fun i => ?_)⟩
    simpa only [atV_post] using (((v i).conv_iff (c i)).mpr (r i)).error

end OAI.NumberTheory.Langlands.Price.SumPrice
