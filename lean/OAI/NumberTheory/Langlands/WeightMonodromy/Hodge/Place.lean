module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Blocks
public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# The local representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

def localPlace (p : ℕ) [Fact p.Prime] : ClosureHom ℚ ℚ_[p] :=
  .of (algebraMap ℚ ℚ_[p])

def Blocks.localRep {p : ℕ} [Fact p.Prime] (B : Blocks p) : FRep ℚ_[p] (AbsGal ℚ_[p]) :=
  B.rep.comp (localPlace p).galMap.toMonoidHom

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
