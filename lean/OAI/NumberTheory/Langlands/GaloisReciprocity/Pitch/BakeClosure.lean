module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Kitchen
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.StockClosure
import OAI.NumberTheory.Langlands.Base.HaveRelay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.GrClose

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

public theorem ovenBake : Oven Bake := by
  exact @ovenBake_of Gr.grAPI Base.haveRelay Fwd.stock

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
