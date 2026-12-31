module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Listen

/-! # The test combining contributions to one target -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {U V : (R.X 1).Act} {N : (R.X 0).Act}

structure Note (E : R.LastEdge) (U : (R.X 1).Act) where
  A : Blend R
  l : A.val ⟶ R.γ.obj U
  m : Mask E

def Note.span (a : Note E U) : E.L.obj a.A.val ⟶ E.S.obj U :=
  E.L.map a.l ≫ E.β.app U ≫ a.m.app U

def Note.pass (a : Note E U) (k : R.γ.obj U ⟶ R.γ.obj V) : Note E V :=
  ⟨a.A,a.l ≫ k,a.m⟩

namespace Receiver

variable (r : Receiver F D) {K : Type} [Fintype K]

def echo (a : Note E U) : Mor (r.lhs a.A ⊗ₒ r.rhs) (r.hit (E.S.obj U)) :=
  (r.seat a.A).inv ≫ₐ r.play a.span

def sound (a : K → Note E U) {W} (x : Beats r.rhs (fun i => r.lhs (a i).A) W) :
    Mor W (r.hit (E.S.obj U)) :=
  ∑ i, x i ≫ₐ r.echo (a i)

def test (a : K → Note E U) : Test r.rhs (fun i => r.lhs (a i).A) :=
  fun _ x => (len D).rk (r.sound a x)

def tail (a : K → Note E U) (c : E.S.obj U ⟶ N) :
    Test r.rhs (fun i => r.lhs (a i).A) :=
  fun _ x => (len D).rk (r.sound a x ≫ₐ r.play c)

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
