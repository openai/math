module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Spool

/-! Station geometry used for descent. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Filter Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}

def Silver {α : Type*} (l : Filter α) := ∃ s ∈ l, Set.Countable s

variable (t)

structure Weather : Prop where
  perch : ∃ p s, h.ValidAt p s
  clear : Clear t
  burner : Burner t
  spool : Spool t
  tail (v) : h.tX.Tail (t.HotX v)
  left (D : Gleaner x U m) : D.Good 1 →
    ∃ l, (aerial h.ex U F m D l).Good ∧ Silver l ∧ ∀ v, ∀ᶠ u in l, t.HotX v u
  right (D : Gleaner x U m) : D.Good 1 →
    ∃ l, (aerial h.ey U G m D l).Good ∧ Silver l ∧ ∀ᶠ q in l, t.HotY q

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
