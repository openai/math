module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- ABI for `Studio.Correct.shadow`. -/
public class DrawShadowAPI : Prop where
  draws {ι : Type} {U : Studio ι} {b : ℕ} {Y : Mint U.heart} {r} :
    U.Correct b → Y.Good r → U.Draws Y (U.shadow Y)

end OAI.NumberTheory.Langlands.LatticeModifications
