module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GreenThumb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
public import OAI.NumberTheory.Langlands.DG.Graph.Chase
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic

/-! # Horizontal subgraph over selected addresses -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory Supply Filter

variable {I : Type} {M : Machine I}

structure Guard.Narrower (g k : Guard M) (U : UFrame I) : Prop where
  accepts : ∀ᶠ i in U.f, ∀ ⦃d X Y⦄ (x : Car (M.R i) (M.bench i).A d X Y),
    g.accepts i x → k.accepts i x

def Guard.Healthy (g : Guard M) (U : UFrame I) :=
  ∀ᶠ i in U.f, g.Coherent i ∧ g.SafeRank i

namespace Hedge

structure Basic (H : Hedge M) : Prop where
  guard : H.guard.Healthy H.st.U
  bank : BankZone H.st.U H.region

variable (H : Hedge M)

abbrev Plot := H.grove.V

theorem Basic.coherent {H : Hedge M} (h : H.Basic) : H.Coherent :=
  h.guard.mono fun _ q => q.1

theorem Grown.ready {H : Hedge M} {a} (j : H.Grown a) : H.Ready a.ag :=
  ⟨j.usage, j.width⟩

theorem Ready.root {H : Hedge M} {a} (h : H.Ready a) :
    H.Grown (a.root M) :=
  ⟨h.usage, h.width, 1, .of_forall fun i => (M.bench i).rank_unit.le⟩

def Single (i : H.Plot) :=
  ∃ a : Aglet I, i.val = a.root M


/-- A smaller graph (on addresses satisfying P). May narrow the guard. -/
structure Plotter (P : Aglet I → Prop) (g : Guard M)
    {A : Graph} (u : A.Map H.grove.graph) : Prop extends H.Basic where
  healthy : g.Healthy H.st.U
  narrow : g.Narrower H.guard H.st.U
  src (i) : P (u.obj i).val.ag
  hits (i : H.Plot) : P i.val.ag → ∃ j, u.obj j = i
  lift {i j} (e : H.grove.edge (u.obj i) (u.obj j)) :
    permits H.st.U g e.shoot →
      ∃ f : A.edge i j, (u.map f).shoot.Same H.st.U e.shoot

variable {H : Hedge M}
  {C : Type} [Category.{0} C] [Preadditive C]
  {X : H.grove.graph.Rep C}
  {P : Aglet I → Prop} {g : Guard M}
  {A : Graph} {u : A.Map H.grove.graph}

lemma Plotter.fully (π : H.Plotter P g u) (h : H.grove.Plants X)
    {i j} (e : H.grove.edge (u.obj i) (u.obj j)) (he : permits H.st.U g e.shoot) :
    ∃ f : A.edge i j, (X.pre u).map f = X.map e := by
  obtain ⟨f,hf⟩ := π.lift e he
  exact ⟨f,h.same _ _ hf⟩

lemma Plotter.span (π : H.Plotter P g u) (h : H.grove.Plants X)
    {i j} (e : H.grove.edge (u.obj i) (u.obj j)) (he : permits H.st.U g e.shoot) :
    (X.pre u).Span (X.map e) := by
  obtain ⟨f,hf⟩ := π.fully h e he
  rw [← hf]
  exact .edge _

end Hedge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
