module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Handshake.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Thin
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich.Zero

/-! # The equipped till -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open _root_.CategoryTheory Limits DG Test Collapse Lab
open scoped NNRat

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)
    (T : Test Q.ι) (m : Q.E → T.Push)

variable {Q T m} {n : ℕ} (h : Q.Covenant T m n)
    {C : DGCat.{0}} [Stable C] {P : Price C.triCat}

namespace Covenant

variable [PushLaw]

omit [Stable C] [Finite σ] in
lemma kills {d} {X : (T.Rep C).Obj} (z : ((m d).mark C).arrow X = 0) :
    Q.Kills T m d X := by
  obtain ⟨_,e⟩ := (m d).recognizes C X
  intro t
  specialize e t
  rw [z,Functor.map_zero,zero_comp] at e
  exact e.symm

include h

omit [PushLaw] in
lemma support_sub (d : Q.E) (k : ℕ) :
    Q.costs.supp (k • d) ⊆ Q.costs.supp d :=
  (Q.costs.dom h.healthy.good.toRegular h.healthy.rows.some _ _).mp
    ⟨k,0,add_zero _⟩

variable [TariffLaw]

lemma split (a : T.Feasible C) (p : P.Complete)
    {d e : Q.E} {X : (T.Rep C).Obj} (z : Q.desk.apart d e)
    (x : (cash Q T m P a).sp d X) (y : (cash Q T m P a).sp e X) :
    T.euler P X = 0 := by
  obtain ⟨k,_,l⟩ := x
  obtain ⟨j,_,r⟩ := y
  have g : Q.desk.apart (k • d) (j • e) :=
    Disjoint.mono (h.support_sub d k) (h.support_sub e j) z
  exact h.rich.euler_zero (h.rich.priced p) X
    (h.apart g X (kills l) (kills r))

variable [SlabLaw] [Price.InitialAPI]

theorem equipped (a : T.Feasible C) (p : P.Complete) :
    @Till.Equipped _ _ _ (cash Q T m P a)
      (inferInstanceAs (Module ℚ≥0 Q.E)) n :=
  letI : Module ℚ≥0 Q.dir.desk.E := inferInstanceAs (Module ℚ≥0 Q.E)
  ⟨h.ready a p, fun r d => v_fraction d r, h.flat P a,
    fun z x y => h.split a p z x y, fun z => h.thin a p z⟩

theorem valid [TillLaw] (a : T.Feasible C) (p : P.Complete) :
    (cash Q T m P a).Valid n :=
  letI : Module ℚ≥0 Q.dir.desk.E := inferInstanceAs (Module ℚ≥0 Q.E)
  TillLaw.valid (h.equipped a p)

end Covenant

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
