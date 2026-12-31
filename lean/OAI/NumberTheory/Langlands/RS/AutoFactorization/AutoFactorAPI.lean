module

public import OAI.NumberTheory.Langlands.RS.AutoFactors
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.HilbRep.LocalSmooth
public import OAI.NumberTheory.Langlands.AutRealization
public import OAI.NumberTheory.Langlands.MGL.WhittakerCoeff

/-! Factorization of the nonvanishing Whittaker coefficient of an automorphic pure vector. -/

public section

namespace OAI.NumberTheory.Langlands.RS

class AutoFactorization (F : Type) [Field F] [NumberField F] : Prop where
  factor {n : ℕ} [NeZero n] {ψ : AddCharacter (Adele F)}
    {σ : HilbDual (MGL n (Adele F))}
    (hψ : ψ.IsGlobal)
    (d : FlathData σ) {x : ∀ v, (σ.loc v).rep}
    (hx : ∀ v, x v ∈ (σ.loc v).rep.localSmooth)
    {t : σ.rep.ASmooth} (ht : σ.rep.aVal t = d.pure x)
    {r : AutoRealization σ.rep} (hn : MGL.whittakerCoeff ψ (r.form t) ≠ 0) :
    ∃ w c, AutoFactors ψ σ.loc x (MGL.whittakerCoeff ψ (r.form t)) w c

end OAI.NumberTheory.Langlands.RS
