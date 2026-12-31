module

public import OAI.NumberTheory.Langlands.LatticeModifications.MintRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.MintPlane
import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Ballad
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.FinalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VeinClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-!
# Raw geometry-coupling fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

theorem mintRaw (l : S.Scope p) : Crochet.MintRaw l := by
  have := Concrete.tagAPI (l.roster Unit)
  have := AG.chartedAPI (l.roster Unit).k
  exact Crochet.mintRaw l veinMixLaw

theorem mintPlane (l : S.Scope p) : Crochet.MintPlane l := by
  have := Concrete.tagAPI (l.roster Unit)
  have := Concrete.shopAPI (l.roster Unit)
  have := AG.chartedAPI (l.roster Unit).k
  have := AG.ampleAPI
  exact Crochet.mintPlane l veinMixLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
