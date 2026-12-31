module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Observation
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MonoView

/-!
# Monochromatic view from ratio monitors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I D ι : Type} [Serre.Available.{0}] {M : Machine I}
  {s : Station I} {h : Heading D ι} {o : Office M D} {r : Reader M D}

@[instance_reducible]
def Observation.monoView
    {m : Monitor (o.screen s) r (o.lease s) (Valuable s h)} (a : Observation m)
    (k : ∀ {p}, Valuable s h p → o.Rules s p) :
    MonoView s h o r where
  see := a.see
  scales := a.scales
  ok x := a.ok x
  ι x := a.ι x
  monic x := a.monic x
  room x := a.range_eq x _ rfl
  claim x _ v := a.range_eq x _ ((k x).airClaim_eq _ v)
  natural x y f t := a.natural x y ((a.pass_iff x y f (k x) (k y)).mpr t)
  lease x y f := (a.pass_iff x y f (k x) (k y)).mp

namespace Office.Laws

variable [AddCommGroup D] {e : Edict M D ι}
  (w : o.Laws e) (g : o.ClearGlass)

@[instance_reducible]
def monoView
    (l : ∀ {p}, Valuable e.st e.head p → o.airRoom e.st p true = ⊥)
    (b : ∀ {p}, Valuable e.st e.head p → o.Bounded e.st p.box) :
    MonoView e.st e.head o (o.reader e.st.U) :=
  (o.observation e.st g w.rules l b).monoView w.rules

variable (f : ∀ {p}, Valuable e.st e.head p → o.FullWindow e.st p)

@[instance_reducible]
def monoViewGlass : MonoView e.st e.head o (o.toViewer.reader e.st.U) :=
  (o.glassObservation e.st g w.rules f).monoView w.rules

theorem monoViewGlass_whole : (w.monoViewGlass g f).Whole :=
  fun x => (o.glassObservation e.st g w.rules f).isIso x (f x).hi

end Office.Laws
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
