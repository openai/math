module

public import OAI.NumberTheory.Langlands.Search.Lower
public import OAI.NumberTheory.Langlands.Search.Geo
public import OAI.NumberTheory.Langlands.Search.Pool

/-! Lower search estimate theorem interface. -/

public section

namespace OAI.NumberTheory.Langlands.Search
open Filter

class LowerResults : Prop where
  lower {I : Type} (d : Setup I)
      {L : I → Type}
      [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
      {S : d.Ω → Type}
      [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
      (H : ∀ w : d.Ω, Score (L w.2) → Score (S w))
      (G : ∀ i, Geo d.g (d.n i) (L i))
      (F : ∀ w : d.Ω, Labels d.g (d.n w.2) → Win d.g (d.n w.2) → Score (L w.2)) :
    (∀ᶠ i in d.U.f, (G i).Valid d.c) →
    (∀ᶠ w in d.W.f, IsGLift (d.cfg w).Λ (H w)) →
    (∀ᶠ w in d.W.f, ExtendsLift (d.cfg w).Λ (H w) (T d.g (d.n w.2) ^ 3)) →
    (∀ᶠ w in d.W.f, (G w.2).Fits (d.cfg w) (F w)) →
    Lower d H (fun w => pool d.g (d.n w.2) (H w) (F w))

end OAI.NumberTheory.Langlands.Search
