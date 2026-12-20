module

public import OAI.NumberTheory.ShaAV.Line.Standard

public section

namespace SAV

/-- Every AV admits a projective reembedding satisfying the Standard
hypotheses. The chosen isomorphism on varieties preserves the group law
and intertwines conjugation by the same field automorphisms. -/
class ReembedKit : Prop where
  reembed (X : AV) : ∃ (Y : AV) (e : X ≃+ Y),
    X.Reg Y e ∧ Y.Reg X e.symm ∧ Y.Standard ∧
    ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.act g x) = Y.act g (e x)

export ReembedKit (reembed)

end SAV
