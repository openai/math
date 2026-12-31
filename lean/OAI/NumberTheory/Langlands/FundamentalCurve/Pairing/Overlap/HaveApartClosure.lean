module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.HaveApart
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailSharp
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.RailTensorSharp

/-! # Hereditary separation -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap

public theorem haveApart : HaveApart where
  apart h r hr ht w v hd _ _ _ _ hf hg sep _ _ hx hy := by
    let t : Rail _ _ := ⟨r,hr⟩
    exact apart_of_tensor h t.hereditary w v hd _ _
      (hf.rat hf.hom) (hg.rat hg.hom) (t.sharpTensor ht hf hg sep) hx hy

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
