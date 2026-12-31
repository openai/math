module

public import OAI.NumberTheory.Langlands.PlayLaws
public import OAI.NumberTheory.Langlands.DG.Discrete

/-!
# Coherence criterion for a performed action

Coherent play inducing the given performance; discreteness in the
category of endofunctors.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore
open DG

variable {C : DGCat.{0}} [Stable C] {A : Ac.{0}} [Tensor A]
    (e : Performance C A)

def Coherent : Prop :=
  (∃ p : Play C A, p.Coherent ∧ p.obj = e.actor ∧ p.orch = e.data ∧ p.action = e.action) ∧
    ∀ v w : List A, (C ⇉ C).NoNeg (e.perform.word v).enh (e.perform.word w).enh

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
