module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Kit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram.PlaceMap
public import OAI.NumberTheory.Langlands.AR.Passive

/-!
# Assembly target

Assembly of a restriction diagram from a kit in a tower of arithmetic systems.
The diagram retains the exact local functors with compatibility with passive panels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac

variable {V A G I Ω : Type} {n : I → ℝ} {e : V → I} {R S : AR n}

/-- Data assembled from a kit and a passive transition. -/
structure Assembly (K : Kit R e A G) (P : AR.Passive Ω R S) where
  C : Ac.{0}
  C' : Ac.{0}
  [ab : Abel C]
  [meas : Measured C]
  [complete : LengthComplete C]
  [ab' : Abel C']
  [meas' : Measured C']
  [complete' : LengthComplete C']
  panel : Panel Ω C C'
  s (v : V) : AF (R.L (e v)) C
  s' (v : V) : AF (S.L (e v)) C'
  iso (v : V) : AI ((P.loc (e v)).seq (s' v)) ((s v).seq panel.J)
  box (x : A → ℝ) (a : V → ℝ) : C
  shrink (x : A → ℝ) (a : V → ℝ) (y : A → ℝ) (b : V → ℝ) : Mor (box x a) (box y b)
  read (v : V) (x : A → ℝ) (a : V → ℝ) (l t : ℝ) :
    Mor (s v ((K.loc v).slab x l t)) (box x a)

namespace Assembly

attribute [instance] ab meas complete ab' meas' complete'

variable {K : Kit R e A G} {P : AR.Passive Ω R S} (M : Assembly K P)

@[implicit_reducible]
def diagram : Diagram M.C V A G where
  loc v := (K.loc v).map (M.s v)
  box := M.box
  shrink := M.shrink
  read := M.read

structure Valid [Fintype V] [Fintype A] (W : World V A G) (rate : ℝ) : Prop where
  valid : M.diagram.Valid W
  bounded (B : Budget G) : K.Bounded W B → M.diagram.Bounded W B
  rate_eq : M.panel.rate = rate
  scales v : (M.s v).Scales (W.n v)
  scales' v : (M.s' v).Scales (W.n v)
  intertwine v g X :
    (M.s' v).map ((P.locOp (e v) g).app X) ≫ₐ ((M.iso v).app X).hom =
      ((M.iso v).app X).hom ≫ₐ (M.panel.action g).app (M.s v X)

end Assembly

/-- Existence target. Only the first passive transition occurs in the output;
the rest serve as stabilization spectators. -/
def AssemblyThm : Prop :=
  ∀ {V A G I Ω : Type} [Fintype V] [Fintype A] {n : I → ℝ} {e : V → I}
    (R : ℕ → AR n) (c : ∀ i, (R i).Stationary)
    (P : ∀ i, AR.Passive Ω (R i) (R (i+1))) (L : Panel.Law Ω)
    (W : World V A G) (K : Kit (R 0) e A G),
    (∀ i, (R i).Flat) → AR.Tower R c P L → K.Valid W (c 0) →
    ∃ M : Assembly K (P 0), M.Valid W L.rate

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
