module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Lyrics

/-! # Adding auxiliary beats to a test -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K J : Type} [Fintype K] [Fintype J]


/-- The tail test is coker of a d, up to δ. -/
def Post (d : V ⟶ U) (c : E.S.obj U ⟶ N) (δ : ℝ) : Prop :=
  E.S.map d ≫ c = 0 ∧ (R.Q 0).r R.f (E.S.obj U) ≤
    (R.Q 0).rk R.f (E.S.map d) + (R.Q 0).rk R.f c + δ

/-- Notes for the larger test using witnesses, from a test and another family. -/
def verse (a : K → Note E U) (d : V ⟶ U) (b : J → Note E V) :
    K ⊕ J → Note E U :=
  Sum.elim a (fun j => (b j).pass (R.γ.map d))

namespace Receiver

variable (r : Receiver F D)

/-- Family of incoming notes is sufficiently spanning. -/
def Full (a : K → Note E U) (δ : ℝ) : Prop :=
  ∀ W (f : Mor W (r.hit (E.S.obj U))), ∃ x, (len D).rk (r.sound a x - f) ≤ δ

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
