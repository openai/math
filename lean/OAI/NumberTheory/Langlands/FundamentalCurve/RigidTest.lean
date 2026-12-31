module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Rigid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow

variable {G : Ground} {k : Type} [Field k] {W : Type} {P : Pool W} {A : Arena G}

/-- Descent of a strict operator having two independent placements. -/
def Scores.ScalarTest (d : Model k P) (s : Scores A d.R) : Prop :=
  ∀ (x : d.R), s.Strict x → ∀ {I J}, Disjoint I J → x ∈ d.onWord I → x ∈ d.onWord J →
    ∃ t : k, x = algebraMap k _ t

theorem Game.rigid {g : Game G k} [g.GraphRules] {s : Scores A g.R}
    (o : g.OperatorRules s) (h : s.ScalarTest g.model) (c) :
    (g.stage c).Rigid where
  nontrivial := Game.GraphRules.nontrivial _
  scalar a ha := by
    obtain ⟨_, _, d, i, j⟩ := Stage.disjoint_words a ha
    apply Game.GraphRules.scalar
    intro x
    exact h _ (o.strict a x) d (Stage.Obs.supp i x) (Stage.Obs.supp j x)

namespace Shadow.Stage

theorem Unary.rigid {M : Type} {d : Model k P} {B : Stage (fun _ : M => d)}
    [Nontrivial d.R] {s : Scores A d.R} {pose}
    (u : B.Unary s pose) (h : s.ScalarTest d) :
    B.Rigid where
  nontrivial := (B.read (pose 1)).toRingHom.domain_nontrivial
  scalar a ha := by
    obtain ⟨_, _, e, i, j⟩ := disjoint_words a ha
    obtain ⟨t, ht⟩ := h _ (u.strict a) e (Obs.supp i _) (Obs.supp j _)
    exact ⟨t, u.injective (ht.trans (AlgHom.commutes _ _).symm)⟩

end Shadow.Stage
end OAI.NumberTheory.Langlands.FundamentalCurve
